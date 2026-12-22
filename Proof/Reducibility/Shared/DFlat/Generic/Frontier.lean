import DFlat.Generic.Relation

namespace DFlat.Trit
open Probe

/-- A frontier step consumes a suffix (after the prescribed swaps),
imposes the local constraints, then appends the new edge keys. -/
structure Event where
  swaps : List Move
  consume : Nat
  fresh : Vec
  rules : Rules

structure Frame where
  keys : Vec
  rules : Rules

def keep (s : Frame) (a : Event) := (Apply s.keys a.swaps).take (s.keys.length-a.consume)
def past (s : Frame) (a : Event) := (Apply s.keys a.swaps).drop (s.keys.length-a.consume)
def after (s : Frame) (a : Event) : Frame :=
  ⟨keep s a ++ a.fresh, a.rules ++ s.rules⟩

def action (s : Frame) (a : Event) : Action :=
  (s.keys.length,a.consume,a.swaps,relation (past s a) a.fresh a.rules)

def Allowed (s : Frame) (a : Event) : Prop :=
  Ordered s.keys.length a.swaps ∧ a.consume ≤ s.keys.length ∧
  compatible (keep s a) (past s a) a.fresh s.rules a.rules ∧
  relation (past s a) a.fresh a.rules ≠ []

instance (s a) : Decidable (Allowed s a) := by
  unfold Allowed compatible
  infer_instance

variable {s : Frame} {a : Event} {x : Nat}

theorem keep_len (s a) : (keep s a).length = s.keys.length-a.consume := by
  simp [keep]

theorem split_keys (s a) : keep s a ++ past s a = Apply s.keys a.swaps :=
  List.take_append_drop _ _

theorem transition (ok : Allowed s a) (inv : Represents s.keys (model s.rules) x) :
    Represents (after s a).keys (model (after s a).rules) (triangleStep x (action s a)) := by
  obtain ⟨ord,_,compat,ne⟩ := ok
  have rep := inv.permute ord rfl
  rw [← split_keys s a] at rep
  intro u len hu
  change u.length = (keep s a ++ a.fresh).length at len
  rw [List.length_append] at len
  let v := u.take (keep s a).length
  let w := u.drop (keep s a).length
  have hl : v.length = (keep s a).length := by
    simp [v, Nat.min_eq_left (show (keep s a).length ≤ u.length by omega)]
  have hw : w.length = a.fresh.length := by simp [w,len]
  have hvw : v++w = u := List.take_append_drop _ _
  rw [← hvw] at hu ⊢
  obtain ⟨hv,hvalid⟩ := valid_append.mp hu
  have pc : enc v < 3^(s.keys.length-a.consume) := by
    simpa only [hl,keep_len] using enc_lt hv
  simp only [action,triangleStep,List.isEmpty_eq_false_iff.mpr ne, Bool.false_eq_true,
    ite_false,after,enc_append v w,hl,keep_len]
  rw [block_fold pc, Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨entry,hentry,hmatch,hprev⟩
    obtain ⟨g,hg,rfl⟩ := mem_relation.mp hentry
    have hgw : a.fresh.map g = w :=
      enc_inj (valid_map hg.1 _) hvalid (by simp [hw]) hmatch
    have bit := (rep (v ++ (past s a).map g)
      (by simp [hl]) (valid_append.mpr ⟨hv,valid_map hg.1 _⟩)).mp
    rw [enc_append, hl, keep_len] at bit
    obtain ⟨f,hf,eq⟩ := bit hprev
    rw [List.map_append] at eq
    obtain ⟨hkeep,heq⟩ := List.append_inj eq (by simp [hl])
    obtain ⟨u,hm,hkey⟩ := glue compat hf hg heq
    exact ⟨u,hm,by rw [hkey,hkeep,hgw]⟩
  · rintro ⟨f,⟨hf,hr⟩,hkey⟩
    have old : model s.rules f :=
      ⟨hf,fun xs q => hr xs (List.mem_append_right _ q)⟩
    have new : model a.rules f :=
      ⟨hf,fun xs q => hr xs (List.mem_append_left _ q)⟩
    rw [List.map_append] at hkey
    obtain ⟨hk,hw'⟩ := List.append_inj hkey (by simp [hl])
    refine ⟨_,mem_relation.mpr ⟨f,new,rfl⟩,congrArg enc hw',?_⟩
    have bit := (rep (v ++ (past s a).map f)
      (by simp [hl]) (valid_append.mpr ⟨hv,valid_map hf _⟩)).mpr
      ⟨f,old,by rw [List.map_append,hk]⟩
    rw [enc_append, hl, keep_len] at bit
    exact bit

def compile : Frame → List Event → List Action
  | _, [] => []
  | s, a::rest => action s a :: compile (after s a) rest

def legal : Frame → List Event → Prop
  | _, [] => True
  | s,a::rest => Allowed s a ∧ legal (after s a) rest

def legalDec : (s : Frame) → (as : List Event) → Decidable (legal s as)
  | _,[] => isTrue trivial
  | s,a::rest =>
    let _ := legalDec (after s a) rest
    inferInstanceAs (Decidable (Allowed s a ∧ legal (after s a) rest))

instance (s as) : Decidable (legal s as) := legalDec s as

def empty : Frame := ⟨[],[]⟩

theorem empty_ok : Represents empty.keys (model empty.rules) 1 := by
  intro u hu _
  have h : u = [] := by simpa [empty] using hu
  subst u
  exact iff_of_true (by decide)
    ⟨fun _ => 0, ⟨fun _ => Nat.zero_lt_succ _,by simp [satisfies,empty]⟩, rfl⟩

theorem run_correct {as : List Event} (h : legal s as)
    (inv : Represents s.keys (model s.rules) x) :
    let last := as.foldl after s
    Represents last.keys (model last.rules) ((compile s as).foldl triangleStep x) := by
  induction as generalizing s x with
  | nil => exact inv
  | cons a rest ih =>
    rw [legal] at h
    exact ih h.2 (transition h.1 inv)

/-- Exact interpretation of each valid output position. No upper
bound on the size of the patch or frontier is used here. -/
theorem initial_relation {as : List Event} (h : legal empty as) :
    let last := as.foldl after empty
    Represents last.keys (model last.rules) ((compile empty as).foldl triangleStep 1) :=
  run_correct h empty_ok

end DFlat.Trit

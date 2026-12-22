import DFlat.Generic.Mirror

/-! Share local triangle relations across all instances of the same
pattern of keys. The cache is checked once, and only the names change. -/
namespace DFlat.Cache
open Probe Trit

abbrev Key := Vec × Vec × Rules
abbrev Cache := List (Key × List Move)

def slow (k : Key) := relation k.1 k.2.1 k.2.2

def sound (db : Cache) : Prop := ∀ e ∈ db, slow e.1 = e.2

instance (db : Cache) : Decidable (sound db) := by unfold sound; infer_instance

def lookup (k : Key) : Cache → List Move
  | [] => slow k
  | (pat,out) :: rest => if k == pat then out else lookup k rest

theorem lookup_ok {db : Cache} (ok : sound db) (k : Key) :
    lookup k db = slow k := by
  induction db with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨pat,out⟩ := e
    rw [lookup]
    split
    · rename_i h
      rw [beq_iff_eq.mp h]
      exact (ok _ List.mem_cons_self).symm
    · exact ih (fun l hl => ok _ (List.mem_cons_of_mem _ hl))

theorem rename_sum (u f : Values) (l : Vec) : sum f (l.map u) = sum (f ∘ u) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,sum,ih,Function.comp_apply]

theorem rename_model {r : Rules} {u f : Values} (h : model (r.map (List.map u)) f) :
    model r (f ∘ u) := by
  refine ⟨fun i => h.1 (u i),fun l hl => ?_⟩
  rw [←rename_sum]
  exact h.2 _ (List.mem_map_of_mem hl)

def keys (p q : Vec) (r : Rules) := (p ++ q ++ r.flatten).eraseDups

def fast (db : Cache) (p q : Vec) (r : Rules) :=
  let u := fun i => (keys p q r).idxOf i
  lookup (p.map u,q.map u,r.map (List.map u)) db

variable {db : Cache} {p q : Vec} {r : Rules}

theorem fast_iff (ok : sound db) (a : Move) : a ∈ fast db p q r ↔ a ∈ relation p q r := by
  let v := keys p q r
  let u := fun i => v.idxOf i
  change a ∈ lookup (p.map u,q.map u,r.map (List.map u)) db ↔ _
  rw [lookup_ok ok]
  simp only [slow,mem_relation,List.map_map]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_,rename_model hf,rfl⟩
  · rintro ⟨f,hf,rfl⟩
    let g := fun (i : Nat) => f (v[i]?.getD 0)
    have eq (i) (hi : i ∈ v) : (g ∘ u) i = f i := by
      simp only [g,u,Function.comp_apply,List.getElem?_eq_getElem
        (List.idxOf_lt_length_of_mem hi),Option.getD_some,List.getElem_idxOf]
    have eq' (i) (hi : i ∈ p ∨ i ∈ q ∨ i ∈ r.flatten) : (g ∘ u) i = f i :=
      eq i (by simpa [v,keys,or_assoc] using hi)
    refine ⟨g,⟨fun _ => hf.1 _,?_⟩,?_⟩
    · intro l hl
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hl
      rw [rename_sum]
      exact sat_congr hf.2 (fun i hi => eq' i (.inr (.inr hi))) z hz
    · rw [List.map_congr_left (f:=g ∘ u) (g:=f) (l:=p) (fun i hi => eq' i (.inl hi)),
          List.map_congr_left (f:=g ∘ u) (g:=f) (l:=q) (fun i hi => eq' i (.inr (.inl hi)))]

theorem fast_ne (ok : sound db) : fast db p q r ≠ [] ↔ relation p q r ≠ [] := by
  have exists_mem (l : List Move) : l ≠ [] ↔ ∃ a, a ∈ l := by cases l <;> simp
  rw [exists_mem,exists_mem]
  simp only [fast_iff ok]

theorem equal_step (ok : sound db) (x n k : Nat) (swaps : List Move) :
    triangleStep x (n,k,swaps,fast db p q r) =
    triangleStep x (n,k,swaps,relation p q r) := by
  by_cases ne : fast db p q r ≠ []
  · have hr := (fast_ne ok).mp ne
    simp only [triangleStep,List.isEmpty_eq_false_iff.mpr ne,
      List.isEmpty_eq_false_iff.mpr hr,Bool.false_eq_true,ite_false]
    apply Nat.eq_of_testBit_eq
    intro i
    let w := 3^(n-k)
    have hp : i%w < 3^(n-k) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hi : i%w + 3^(n-k)*(i/w) = i := Nat.mod_add_div _ _
    conv => lhs; arg 2; rw [←hi]
    conv => rhs; arg 2; rw [←hi]
    apply Bool.eq_iff_iff.mpr
    rw [block_fold hp,block_fold hp]
    simp only [fast_iff ok]
  · have hr := mt (fast_ne (p:=p) (q:=q) (r:=r) ok).mpr ne
    rw [show fast db p q r = [] from Classical.byContradiction ne,
        show relation p q r = [] from Classical.byContradiction hr]

def okStep (db : Cache) (s : Frame) (a : Event) :=
  Ordered s.keys.length a.swaps ∧ a.consume ≤ s.keys.length ∧
  compatible (keep s a) (past s a) a.fresh s.rules a.rules ∧
  fast db (past s a) a.fresh a.rules ≠ []

instance (db s a) : Decidable (okStep db s a) := by unfold okStep compatible; infer_instance

def check (db : Cache) : Frame → List Event → Bool
  | _, [] => true
  | s, a::rest => decide (okStep db s a) && check db (after s a) rest

def actions (db : Cache) : Frame → List Event → List Action
  | _, [] => []
  | s, a::rest =>
    (s.keys.length,a.consume,a.swaps,fast db (past s a) a.fresh a.rules) ::
        actions db (after s a) rest

theorem to_legal {s es} (ok : sound db) (h : check db s es = true) : legal s es := by
  induction es generalizing s with
  | nil => trivial
  | cons a es ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq,okStep,fast_ne ok] at h
    exact ⟨h.1,ih h.2⟩

theorem run_eq (ok : sound db) (es : List Event) (s x) :
    (actions db s es).foldl triangleStep x = (compile s es).foldl triangleStep x := by
  induction es generalizing s x with
  | nil => rfl
  | cons a es ih =>
    rw [actions,compile,List.foldl_cons,List.foldl_cons,equal_step ok,ih]
    rfl

def init (db : Cache) (es : List Event) (cnv : List Layer) :=
  initial (actions db empty es) cnv

theorem init_eq (ok : sound db) (es cnv) : init db es cnv = Slice.seed es cnv := by
  simp only [init,Slice.seed,initial,run_eq ok]

theorem certify {g as b gs cnv net k} (ok : sound db)
    (prog : Slice.Program g as b) (h : Slice.Routing g.ring gs cnv net)
    (covered : Verified gs net (init db as cnv) k (validMask gs)) :
    Trace.Certified g k := by
  rw [init_eq ok] at covered
  exact Slice.certified prog h covered

end DFlat.Cache

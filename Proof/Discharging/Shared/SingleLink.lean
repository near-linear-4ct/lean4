import DFlat.Flat.SingleStates
import DFlat.Flat.SingleSuite
import NineBatch

namespace DFlat.Flat.Single
open Cartwheel Cartwheel.Cover Tree

def byId (original extra : Book) (n : Nat) :=
  if n < 16384 then Cover.ref original n else Cover.ref extra (n-16384)

def resolves (original extra : Book) (word : List Nat) : Clauses → Nat → Bool
  | [],_ => true
  | c::cs,z =>
    match byId original extra (z%32768) with
    | none => false
    | some k => (refines k.base word && c == k.clause) &&
        resolves original extra word cs (z/32768)

variable {b p : Book} {w : List Nat} {cs : Clauses} {n : Nat}

theorem seed_safe (hb : All b) (hp : All p) (h : resolves b p w cs n = true) :
    Safe w cs := by
  induction cs generalizing n with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ e; contradiction
  | cons c cs ih =>
    rw [resolves] at h
    split at h
    · contradiction
    next key e =>
      have allowed : Excludes key := by
        unfold byId at e
        split at e
        · exact hb.get e
        exact hp.get e
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      intro n e f G t x F deg root word spins no clause mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact allowed w h.1.1 t deg root word spins no clause (List.mem_singleton.mpr h.1.2)
      exact ih h.2 t deg root word spins no _ m

def eligible (w : List Nat) := (w.all (· ≤ 8)) && w.any (7 ≤ ·)

def selected (xs : Items) : Groups :=
  (xs.filter fun p => !(p.2.2.isEmpty)).map fun p => (p.1,p.2.2)

noncomputable def agrees (b p : Book) (ws : List (List Nat)) (xs : Items) (offset n : Nat)
    (refs : List Nat) :=
  ((ws.filter eligible == xs.map Prod.fst) && (selected xs == (groups.drop offset).take n)) &&
  ((xs.length == refs.length) &&
   (xs.zip refs).all fun e => resolves b p e.1.1 e.1.2.1 e.2)

def Covered (ws : List (List Nat)) :=
  ∀ w ∈ ws, eligible w = true → ∃ cs boxes, Safe w cs ∧
    Valid (ledger w) w.length cs boxes (seed 41) ∧
    ∀ bits ∈ boxes, State.mk w bits ∈ states

theorem cover (hb : All b) (hp : All p) (ws : List (List Nat)) (xs : Items)
    (solved : Checked xs) (offset n : Nat) (refs : List Nat)
    (proof : agrees b p ws xs offset n refs = true) : Covered ws := by
  simp only [agrees,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at proof
  obtain ⟨⟨words,sel⟩,len,terms⟩ := proof
  intro w hw hex
  have member := List.mem_filter.mpr ⟨hw,hex⟩
  rw [words] at member
  obtain ⟨⟨a,claims,boxes⟩,inside,rfl⟩ := List.mem_map.mp member
  have zip : (a,claims,boxes) ∈ (xs.zip refs).map Prod.fst := by
    rw [List.map_fst_zip (Nat.le_of_eq len)]
    exact inside
  obtain ⟨⟨j,k⟩,mem,eq⟩ := List.mem_map.mp zip
  change j = _ at eq
  subst j
  refine ⟨claims,boxes,seed_safe hb hp (terms _ mem),solved _ inside,?_⟩
  intro bits h
  have included : (a,boxes) ∈ selected xs := by
    have ne : boxes.isEmpty = false := by cases boxes <;> simp_all
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨inside,by simp [ne]⟩,rfl⟩
  rw [sel] at included
  have belongs := List.mem_of_mem_drop (List.mem_of_mem_take included)
  exact List.mem_flatMap.mpr ⟨(a,boxes),belongs,List.mem_map.mpr ⟨bits,h,rfl⟩⟩

theorem empty : Covered [] := by simp [Covered]
theorem append {xs ys} (p : Covered xs) (q : Covered ys) : Covered (xs++ys) := by
  intro a h
  exact (List.mem_append.mp h).elim (p a) (q a)

end DFlat.Flat.Single

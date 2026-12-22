import SingleUse

namespace DFlat.Flat.QuickLink
open Cartwheel Cartwheel.Cover Single Rules.Wheel

abbrev Index := Nat → Option Key

noncomputable def Sound (f : Index) := ∀ n k, f n = some k → Excludes k

noncomputable def node (cut : Nat) (l r : Index) : Index := fun n =>
  if n < cut then l n else r n

noncomputable def leaf (ks : List Key) : Index := fun n => ks[n%16]?

theorem branch {l r : Index} (cut : Nat) (hl : Sound l) (hr : Sound r) : Sound (node cut l r) := by
  intro n k e
  unfold node at e
  split at e
  · exact hl n k e
  · exact hr n k e

theorem tip {ks} (h : Packed ks) : Sound (leaf ks) :=
  fun _ _ e => h _ (List.mem_of_getElem? e)

noncomputable def fits : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => (x == 9 || x == y) && fits xs ys
  | _,_ => false

theorem fits_ok {a w : List Nat} (e : fits a w = true) : refines a w = true := by
  suffices a.length = w.length ∧ ∀ j < a.length,
      (a[j]?).getD 9 = 9 ∨ (a[j]?).getD 9 = (w[j]?).getD 9 by
    unfold refines
    refine Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr this.1,List.all_eq_true.mpr ?_⟩
    intro i m
    have := this.2 (i-1) (by have := List.mem_range'.mp m;omega)
    simp only [Bool.or_eq_true,beq_iff_eq]
    exact this
  induction a generalizing w with
  | nil =>
    cases w
    · simp
    · contradiction
  | cons x xs ih =>
    cases w with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp e
      obtain ⟨len,p⟩ := ih t
      refine ⟨by simp [len],?_⟩
      intro i m
      cases i with
      | zero => simpa using h
      | succ j => exact p j (Nat.lt_of_succ_lt_succ m)

noncomputable def resolves (f : Index) (w : List Nat) : Tree.Clauses → Nat → Bool
  | [],_ => true
  | c::cs,z =>
    match f (z%32768) with
    | none => false
    | some k => (fits k.base w && c == k.clause) && resolves f w cs (z/32768)

theorem safe {f : Index} (hf : Sound f) {w : List Nat} {cs : Tree.Clauses} {z : Nat}
    (h : resolves f w cs z = true) : Safe w cs := by
  induction cs generalizing z with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ e; contradiction
  | cons c cs ih =>
    rw [resolves] at h
    split at h
    · contradiction
    next k e =>
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      intro n e' g G t x F deg root word spins no clause mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact hf _ _ e w (fits_ok h.1.1) t deg root word spins no clause
          (List.mem_singleton.mpr h.1.2)
      exact ih h.2 t deg root word spins no _ m

noncomputable def agrees (f : Index) (ws : List (List Nat)) (xs : Items) (offset n : Nat)
    (refs : List Nat) :=
  ((ws.filter eligible == xs.map Prod.fst) && (selected xs == (groups.drop offset).take n)) &&
  ((xs.length == refs.length) &&
   (xs.zip refs).all fun e => resolves f e.1.1 e.1.2.1 e.2)

theorem cover {f : Index} (hf : Sound f) (ws : List (List Nat)) (xs : Items)
    (solved : Checked xs) (offset n : Nat) (refs : List Nat)
    (proof : agrees f ws xs offset n refs = true) : Covered ws := by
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
  refine ⟨claims,boxes,safe hf (terms _ mem),solved _ inside,?_⟩
  intro bits h
  have included : (a,boxes) ∈ selected xs := by
    have ne : boxes.isEmpty = false := by cases boxes <;> simp_all
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨inside,by simp [ne]⟩,rfl⟩
  rw [sel] at included
  have belongs := List.mem_of_mem_drop (List.mem_of_mem_take included)
  exact List.mem_flatMap.mpr ⟨(a,boxes),belongs,List.mem_map.mpr ⟨bits,h,rfl⟩⟩

end DFlat.Flat.QuickLink

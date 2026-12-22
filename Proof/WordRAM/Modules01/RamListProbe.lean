import RamProbe

/-! Plans for lists of words. A leaf fixes the list of expressions and
hence its length. The words computed by those expressions may vary. -/

namespace DFlat.Ram.Probe
open GraphMinor.Compute

variable {ι : Type} {M : Model ι} {P Q : ι → Prop}
    {u : ι → ℕ} {v z : ι → List ℕ}

def Block (M : Model ι) (P : ι → Prop) (v : ι → List ℕ) : Prop :=
  Plan M (fun i es => List.Forall₂ (fun a x => Has M i a x) es (v i)) P

namespace Block

theorem mono (p : Block M P v) (sub : ∀ i, Q i → P i) : Block M Q v :=
  Plan.restrict p sub

private theorem congr (p : Block M P v) (same : ∀ i, P i → v i = z i) : Block M P z :=
  Plan.map p id (fun i _ h r => same i h ▸ r)

theorem nil (M : Model ι) (P : ι → Prop) : Block M P (fun _ => []) :=
  .leaf [] (fun _ _ => .nil)

theorem cons (p : Word M P u) (q : Block M P v) : Block M P (fun i => u i :: v i) := by
  refine Plan.bind p fun a => Plan.map (q.mono (fun _ h => h.1)) (List.cons a) ?_
  exact fun _ _ h r => .cons h.2 r

private theorem append_rel {i : ι} {es as' : List Expr} {xs ys : List ℕ}
    (l : List.Forall₂ (fun a x => Has M i a x) es xs)
    (r : List.Forall₂ (fun a x => Has M i a x) as' ys) :
    List.Forall₂ (fun a x => Has M i a x) (es ++ as') (xs ++ ys) := by
  induction l with
  | nil => exact r
  | cons hab _ ih => exact .cons hab ih

theorem append (p : Block M P v) (q : Block M P z) :
    Block M P (fun i => v i ++ z i) := by
  refine Plan.bind p fun es => Plan.map (q.mono (fun _ h => h.1)) (es ++ ·) ?_
  exact fun _ _ h r => append_rel h.2 r

theorem length (p : Block M P v) : Plan M (fun i n => (v i).length = n) P :=
  Plan.map p List.length (fun _ _ _ r => r.length_eq.symm)

private theorem parts {a : Expr} {es : List Expr}
    (ok : ∀ i, P i → List.Forall₂ (fun a x => Has M i a x) (a :: es) (v i)) :
    Word M P (fun i => (v i).headD 0) ∧
      (∀ i, P i → List.Forall₂ (fun a x => Has M i a x) es (v i).tail) ∧
      (∀ i, P i → (v i).headD 0 :: (v i).tail = v i) := by
  have split (i : ι) (h : P i) :
      Has M i a ((v i).headD 0) ∧
        List.Forall₂ (fun a x => Has M i a x) es (v i).tail ∧
        (v i).headD 0 :: (v i).tail = v i := by
    have rel := ok i h
    generalize v i = xs at rel ⊢
    cases rel
    exact ⟨‹Has M i a _›,‹List.Forall₂ _ es _›,rfl⟩
  exact ⟨.leaf a (fun i h => (split i h).1),
    fun i h => (split i h).2.1,fun i h => (split i h).2.2⟩

private theorem map_fixed (es : List Expr) (f : ι → ℕ → ℕ)
    (ok : ∀ i, P i → List.Forall₂ (fun a x => Has M i a x) es (v i))
    (step : ∀ (Q : ι → Prop) (u : ι → ℕ), (∀ i, Q i → P i) → Word M Q u →
      (∀ i, Q i → u i ∈ v i) → Word M Q (fun i => f i (u i))) :
    Block M P (fun i => (v i).map (f i)) := by
  induction es generalizing v with
  | nil =>
    apply (nil M P).congr
    intro i h
    rw [List.eq_nil_of_length_eq_zero (ok i h).length_eq.symm]
    rfl
  | cons a es ih =>
    obtain ⟨head,rest,shape⟩ := parts ok
    have image := step P (fun i => (v i).headD 0) (fun _ h => h) head (by
      intro i h
      exact shape i h ▸ (List.mem_cons_self : (v i).headD 0 ∈ (v i).headD 0 :: (v i).tail))
    have images := ih rest (fun Q u sub word mem => step Q u sub word (by
      intro i h
      exact shape i (sub i h) ▸ List.mem_cons_of_mem _ (mem i h)))
    apply (cons image images).congr
    intro i h
    conv_rhs => rw [← shape i h]
    rfl

theorem map (p : Block M P v) (f : ι → ℕ → ℕ)
    (step : ∀ (Q : ι → Prop) (u : ι → ℕ), (∀ i, Q i → P i) → Word M Q u →
      (∀ i, Q i → u i ∈ v i) → Word M Q (fun i => f i (u i))) :
    Block M P (fun i => (v i).map (f i)) := by
  refine Plan.bind p fun es => map_fixed es f (fun _ h => h.2) ?_
  exact fun Q u sub word mem => step Q u (fun i h => (sub i h).1) word mem

private theorem fold_fixed (es : List Expr) (f : ι → ℕ → Bool) (base : Bool)
    (op : Bool → Bool → Bool)
    (ok : ∀ i, P i → List.Forall₂ (fun a x => Has M i a x) es (v i))
    (step : ∀ (Q : ι → Prop) (u : ι → ℕ), (∀ i, Q i → P i) → Word M Q u →
      (∀ i, Q i → u i ∈ v i) → Known M Q (fun i => f i (u i))) :
    Known M P (fun i => (v i).foldr (fun x b => op (f i x) b) base) := by
  induction es generalizing v with
  | nil =>
    apply (Known.fixed M P base).congr
    intro i h
    rw [List.eq_nil_of_length_eq_zero (ok i h).length_eq.symm]
    rfl
  | cons a es ih =>
    obtain ⟨head,rest,shape⟩ := parts ok
    have check := step P (fun i => (v i).headD 0) (fun _ h => h) head (by
      intro i h
      exact shape i h ▸ (List.mem_cons_self : (v i).headD 0 ∈ (v i).headD 0 :: (v i).tail))
    have checks := ih rest (fun Q u sub word mem => step Q u sub word (by
      intro i h
      exact shape i (sub i h) ▸ List.mem_cons_of_mem _ (mem i h)))
    apply (check.op checks op).congr
    intro i h
    conv_rhs => rw [← shape i h]
    rfl

theorem all (p : Block M P v) (f : ι → ℕ → Bool)
    (step : ∀ (Q : ι → Prop) (u : ι → ℕ), (∀ i, Q i → P i) → Word M Q u →
      (∀ i, Q i → u i ∈ v i) → Known M Q (fun i => f i (u i))) :
    Known M P (fun i => (v i).all (f i)) := by
  refine Plan.bind p fun es => (fold_fixed es f true Bool.and (fun _ h => h.2)
    (fun Q u sub word mem => step Q u (fun i h => (sub i h).1) word mem)).congr ?_
  intro i _
  induction v i with
  | nil => rfl
  | cons x xs ih => simp [List.all, ih]

theorem any (p : Block M P v) (f : ι → ℕ → Bool)
    (step : ∀ (Q : ι → Prop) (u : ι → ℕ), (∀ i, Q i → P i) → Word M Q u →
      (∀ i, Q i → u i ∈ v i) → Known M Q (fun i => f i (u i))) :
    Known M P (fun i => (v i).any (f i)) := by
  refine Plan.bind p fun es => (fold_fixed es f false Bool.or (fun _ h => h.2)
    (fun Q u sub word mem => step Q u (fun i h => (sub i h).1) word mem)).congr ?_
  intro i _
  induction v i with
  | nil => rfl
  | cons x xs ih => simp [List.any, ih]

private theorem of_fixed_size (n : ℕ) (size : ∀ i, P i → (v i).length = n)
    (get : ∀ j < n, Word M P (fun i => (v i)[j]?.getD 0)) : Block M P v := by
  induction n generalizing v with
  | zero =>
    exact (nil M P).congr fun i h => (List.eq_nil_of_length_eq_zero (size i h)).symm
  | succ n ih =>
    have tail : Block M P (fun i => (v i).tail) := by
      apply ih (fun i h => by simp [List.length_tail,size i h])
      intro j hj
      refine Plan.map (get (j+1) (by omega)) id ?_
      intro i _ _ r
      simpa only [id,List.getElem?_tail] using r
    apply (cons (get 0 (by omega)) tail).congr
    intro i hi
    have len := size i hi
    cases h : v i with
    | nil => simp [h] at len
    | cons x xs => rfl

theorem of_size (p : Plan M (fun i n => (v i).length = n) P)
    (get : ∀ (j : ℕ) (Q : ι → Prop), (∀ i, Q i → P i) →
      (∀ i, Q i → j < (v i).length) → Word M Q (fun i => (v i)[j]?.getD 0)) :
    Block M P v := by
  refine Plan.bind p fun n => of_fixed_size n (fun _ h => h.2) ?_
  exact fun j hj => get j _ (fun _ h => h.1) (fun _ h => h.2.symm ▸ hj)

end Block

#print axioms Block.mono
#print axioms Block.nil
#print axioms Block.cons
#print axioms Block.append
#print axioms Block.length
#print axioms Block.map
#print axioms Block.all
#print axioms Block.any
#print axioms Block.of_size

end DFlat.Ram.Probe

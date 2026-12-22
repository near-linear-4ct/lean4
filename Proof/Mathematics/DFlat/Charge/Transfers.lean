import DFlat.Charge.Packing

/-! Lemma 6.1 from the edge bound in Lemma 7.1, and the saturation
case used in Lemma 7.3. -/

namespace DFlat.Charge.Graph
variable {n : Nat} {G : Graph n} {φ : Fin n → Fin n → Int} {x : Fin n}

/-- The integrality and sign conventions are those of §4. -/
def nonnegative (G : Graph n) (φ : Fin n → Fin n → Int) :=
  ∀ a b, b ∈ G.nb a → 0 ≤ φ a b

private theorem outgoing (hn : G.nonnegative φ) (x : Fin n) (s : List (Fin n)) :
    0 ≤ (s.map (fun y => G.sent φ x y)).sum := by
  induction s with
  | nil => exact Int.le_refl _
  | cons y s ih =>
    rw [List.map_cons,List.sum_cons,sent]
    split
    · exact Int.add_nonneg (hn _ _ (by assumption)) ih
    · omega

private theorem incoming (K : Nat) (lim : ∀ y ∈ G.nb x, φ y x ≤ K)
    (s : List (Fin n)) :
    (s.map (fun y => G.sent φ y x)).sum ≤ K * ((s.filter fun y => decide (y ∈ G.nb x)).length : Int) ∧
    ((s.map (fun y => G.sent φ y x)).sum = K * ((s.filter fun y => decide (y ∈ G.nb x)).length : Int) →
      ∀ y ∈ s, y ∈ G.nb x → φ y x = K) := by
  induction s with
  | nil => simp
  | cons y s ih =>
    rw [List.map_cons,List.sum_cons,List.filter_cons,sent]
    by_cases e : y ∈ G.nb x
    · rw [ite_eq_left (G.sym e), ite_eq_left (decide_eq_true e), List.length_cons,
        Int.natCast_add, Int.natCast_one,Int.mul_add,Int.mul_one]
      have := lim y e
      refine ⟨by omega, ?_⟩
      intro h v hv m
      rcases List.mem_cons.mp hv with rfl|q
      · omega
      · exact ih.2 (by omega) _ q m
    · rw [ite_eq_right (fun p => e (G.sym p)),ite_eq_right (by simpa using e),Int.zero_add]
      refine ⟨ih.1,?_⟩
      intro h v hv m
      rcases List.mem_cons.mp hv with rfl|q
      · contradiction
      · exact ih.2 h _ q m

/-- The equality case enforces saturation at every incident edge. -/
theorem transfer_bound (hn : G.nonnegative φ) (K : Nat)
    (lim : ∀ y ∈ G.nb x, φ y x ≤ K) :
    G.finalCharge φ x ≤ 10 * (6 - (G.degree x : Int)) + K * (G.degree x : Int) ∧
    (G.finalCharge φ x = 10 * (6 - (G.degree x : Int)) + K * (G.degree x : Int) →
      ∀ y ∈ G.nb x, φ y x = K) := by
  let vs := List.finRange n
  let ns := vs.filter fun y => decide (y ∈ G.nb x)
  have nslen : ns.length = G.degree x := by
    apply Nat.le_antisymm
    · apply (List.filter_sublist.nodup (List.nodup_finRange n)).length_le_of_subset
      intro y hy
      exact of_decide_eq_true (List.mem_filter.mp hy).2
    · apply (G.simple x).length_le_of_subset
      intro y hy
      exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hy⟩
  obtain ⟨h,eq⟩ := incoming K lim vs
  unfold ns at nslen
  rw [nslen] at h eq
  have d := outgoing hn x vs
  unfold vs at *
  unfold finalCharge
  exact ⟨by omega,fun p y hy => eq (by omega) y (List.mem_finRange _) hy⟩

theorem upper_of_eight (hn : G.nonnegative φ)
    (eight : ∀ a b, b ∈ G.nb a → φ a b ≤ 8) : G.upperBound (G.finalCharge φ) := by
  intro x
  have h := (transfer_bound (x := x) hn 8 (fun y e => eight y x (G.sym e))).1
  omega

theorem upper_consequences {T : Fin n → Int} (tr : G.LocalTriangles) (ub : G.upperBound T)
    (x : Fin n) : T x ≤ 54 ∧ (31 ≤ G.degree x → 31 * T x ≤ -2 * (G.degree x : Int)) := by
  have := ub x
  have := tr.minDeg x
  omega

theorem saturated_twelve (hn : G.nonnegative φ) (large : 12 ≤ G.degree x)
    (pos : 0 ≤ G.finalCharge φ x) (five : ∀ y ∈ G.nb x, φ y x ≤ 5) :
    G.degree x = 12 ∧ G.finalCharge φ x = 0 ∧ ∀ y ∈ G.nb x, φ y x = 5 := by
  obtain ⟨h,eq⟩ := transfer_bound hn 5 five
  exact ⟨by omega,by omega,eq (by omega)⟩

/-- For Lemma 7.3 we need the two degree constraints of Figure 9
and exclusion of the all-five wheel of Figure 10. The cyclic order
is encoded here by a relation on consecutive rim vertices. -/
theorem large_vertex (P : Prop) (rim : Fin n → Fin n → Prop)
    (hn : G.nonnegative φ) (large : 12 ≤ G.degree x) (pos : 0 ≤ G.finalCharge φ x)
    (five : ¬P → ∀ y ∈ G.nb x, φ y x ≤ 5)
    (fig9a : ¬P → ∀ y ∈ G.nb x, φ y x = 5 → ∃ z ∈ G.nb x, rim y z ∧ G.degree z = 5)
    (fig9b : ¬P → ∀ y ∈ G.nb x, ∀ z ∈ G.nb x, rim y z →
      G.degree z = 5 → φ z x = 5 → G.degree y = 5)
    (fig10 : G.degree x = 12 → (∀ y ∈ G.nb x, G.degree y = 5) → P) : P := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨deg,_,full⟩ := saturated_twelve hn large pos (five miss)
  apply miss
  apply fig10 deg
  intro y hy
  obtain ⟨z,hz,r,d⟩ := fig9a miss y hy (full y hy)
  exact fig9b miss y hy z hz r d (full z hz)

end DFlat.Charge.Graph

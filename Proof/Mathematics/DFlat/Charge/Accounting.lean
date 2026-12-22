import DFlat.Charge.Ball

/-! Lemmas 4.3 and 6.6, and the first half of §6.3.
The only charge estimate needed is the first inequality of Lemma 6.1. -/

namespace DFlat.Charge
open Classical
noncomputable section
variable {n : Nat}

private theorem sumAdd (s : List (Fin n)) (p q : Fin n → Int) :
    (s.map (fun x => p x + q x)).sum = (s.map p).sum + (s.map q).sum := by
  induction s with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem commute (s t : List (Fin n)) (p : Fin n → Fin n → Int) :
    (s.map fun x => (t.map fun y => p x y).sum).sum =
    (t.map fun y => (s.map fun x => p x y).sum).sum := by
  induction s with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    induction t with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons,List.sum_cons,← ih]
      rfl
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [sumAdd, ih]

namespace Graph
variable (G : Graph n)

def degreeSum (s : List (Fin n)) := (s.map G.degree).sum

/-- φ is only used at adjacent vertices. -/
def sent (φ : Fin n → Fin n → Int) (x y : Fin n) : Int :=
  if y ∈ G.nb x then φ x y else 0

def finalCharge (φ : Fin n → Fin n → Int) (x : Fin n) : Int :=
  10 * (6 - (G.degree x : Int)) +
    (((List.finRange n).map (fun y => G.sent φ y x)).sum -
     ((List.finRange n).map (fun y => G.sent φ x y)).sum)

private theorem sumCharge (φ : Fin n → Fin n → Int) (s : List (Fin n)) :
    (s.map (G.finalCharge φ)).sum =
      10 * (6 * (s.length : Int) - G.degreeSum s) +
      ((s.map fun x => ((List.finRange n).map (fun y => G.sent φ y x)).sum).sum -
       (s.map fun x => ((List.finRange n).map (fun y => G.sent φ x y)).sum).sum) := by
  induction s with
  | nil => simp [degreeSum]
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,degreeSum] at ih ⊢
    rw [ih,finalCharge]
    omega

/-- Lemma 4.3. The Euler hypothesis is the degree sum identity for a
triangulation. Cancellation works for any integral transfers. -/
theorem conservation (φ : Fin n → Fin n → Int)
    (euler : G.degreeSum (List.finRange n) + 12 = 6 * n) :
    ((List.finRange n).map (G.finalCharge φ)).sum = 120 := by
  rw [sumCharge, List.length_finRange, commute _ _ (G.sent φ)]
  omega

variable (T : Fin n → Int)
def U (x : Fin n) : Prop := 0 < T x ∨ T x = 0 ∧ 9 ≤ G.degree x
def good (x : Fin n) : Prop := T x = 0 ∧ G.degree x ≤ 8
def W (x : Fin n) : Prop := ∀ y, G.Near x 12 y → G.good T y

def upperBound : Prop := ∀ v, T v ≤ 60 - 2 * (G.degree v : Int)

variable {G T}
theorem degreeU (ub : G.upperBound T) {x : Fin n} (h : G.U T x) :
    G.degree x ≤ 30 := by
  have := ub x
  unfold U at h
  omega

theorem degreeW {x : Fin n} (h : G.W T x) : G.degree x ≤ 8 := (h _ (.self _)).2

theorem W_to_ball {x y : Fin n} (h : G.W T x) (p : G.Near x 12 y) :
    G.Ball x 12 y := by
  suffices ∀ k, k ≤ 12 → ∀ z, G.Near x k z → G.Ball x k z from this 12 (by decide) y p
  intro k le z q
  induction q with
  | self => exact ⟨.self _,.inl rfl⟩
  | step r e ih =>
    have b := ih (by omega)
    exact ⟨.step b.1 b.2 e, .inr (h _ ((Near.step r e).mono le)).2⟩

private def which (s : List (Fin n)) (P : Fin n → Prop) :=
  s.filter (fun v => decide (P v))

private theorem ledger (tr : G.LocalTriangles) (ub : G.upperBound T) (s : List (Fin n)) :
    G.degreeSum (which s fun v => (T v < 0)) + 31 * (s.map T).sum ≤
      31 * 54 * ((which s fun v => (T v > 0)).length : Int) := by
  induction s with
  | nil => simp [which,degreeSum]
  | cons x l ih =>
    have h := ub x
    have m := tr.minDeg x
    simp only [which,degreeSum,List.filter_cons,List.map_cons,List.sum_cons] at ih ⊢
    split <;> split <;> simp only [List.map_cons,List.sum_cons,List.length_cons,decide_eq_true_eq] at * <;> omega

/-- Lemma 6.6 with an explicit constant. Integer charge is important. -/
theorem negative_degree (tr : G.LocalTriangles) (ub : G.upperBound T)
    (total : ((List.finRange n).map T).sum = 120) :
    G.degreeSum (vertices fun v => T v < 0) <
       31 * 54 * (vertices fun v => T v > 0).length := by
  have h := ledger tr ub (List.finRange n)
  rw [total] at h
  change (G.degreeSum (vertices fun v => T v < 0) : Int) + 31 * 120 ≤
    31 * 54 * ((vertices fun v => T v > 0).length : Int) at h
  omega

private theorem bad_sum (ub : G.upperBound T) (s : List (Fin n)) :
    G.degreeSum (which s fun v => (¬G.good T v)) ≤
    G.degreeSum (which s fun v => (T v < 0)) +
      30 * (which s fun v => (G.U T v)).length := by
  induction s with
  | nil => simp [which,degreeSum]
  | cons x l ih =>
    have h := ub x
    have classify : ¬ G.good T x → ¬ T x < 0 → G.U T x := by unfold good U; omega
    have bound : G.U T x → G.degree x ≤ 30 := degreeU ub
    simp only [which,degreeSum,List.filter_cons] at ih ⊢
    split <;> split <;> split <;>
      simp only [List.map_cons,List.sum_cons,List.length_cons,decide_eq_true_eq] at * <;>
      first | omega | grind

theorem bad_degree (tr : G.LocalTriangles) (ub : G.upperBound T)
    (total : ((List.finRange n).map T).sum = 120) :
    G.degreeSum (vertices fun v => ¬G.good T v) ≤ 1704 * (vertices (G.U T)).length := by
  have h := negative_degree tr ub total
  have b := bad_sum ub (List.finRange n)
  have sub : (vertices fun v => T v > 0) ⊆ vertices (G.U T) := by
    intro x hx
    exact mem_vertices.mpr (.inl (mem_vertices.mp hx))
  have c := (nodup_vertices _).length_le_of_subset sub
  change G.degreeSum (vertices fun v => ¬G.good T v) ≤
      G.degreeSum (vertices fun v => T v < 0) + 30 * (vertices (G.U T)).length at b
  omega

theorem cover (G : Graph n) (T : Fin n → Int) :
    List.finRange n ⊆ vertices (G.W T) ++
      (vertices fun v => ¬G.good T v).flatMap (fun v => G.extended v 12) := by
  intro x _
  by_cases w : G.W T x
  · exact List.mem_append.mpr (.inl (mem_vertices.mpr w))
  unfold W at w
  obtain ⟨y,q⟩ := Classical.not_forall.mp w
  obtain ⟨p,bad⟩ := Classical.not_imp.mp q
  obtain ⟨z,b,e⟩ := firstFailure (G.good T) (fun _ h => h.2) p bad
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
    ⟨z,mem_vertices.mpr b,mem_vertices.mpr e⟩))

private theorem cover_size (tr : G.LocalTriangles) (s : List (Fin n)) (k : Nat) :
    (s.flatMap (fun v => G.extended v k)).length ≤ 5^k * G.degreeSum s := by
  induction s with
  | nil => simp [degreeSum]
  | cons x l ih =>
    simp only [degreeSum,List.flatMap_cons,List.map_cons,List.sum_cons,List.length_append] at *
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.le_of_lt (extended_bound tr _ _)) ih

theorem accounting (tr : G.LocalTriangles) (ub : G.upperBound T)
    (total : ((List.finRange n).map T).sum = 120) :
    n ≤ (vertices (G.W T)).length + 5^12 * (1704 * (vertices (G.U T)).length) := by
  have h := (List.nodup_finRange n).length_le_of_subset (G.cover T)
  rw [List.length_finRange,List.length_append] at h
  exact Nat.le_trans h (Nat.add_le_add_left
     (Nat.le_trans (cover_size tr _ _) (Nat.mul_le_mul_left _ (bad_degree tr ub total))) _)

end Graph
end
end DFlat.Charge

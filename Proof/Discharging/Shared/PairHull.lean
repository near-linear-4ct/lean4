import FlatPairSound

/-! Several concrete intervals can use the same pair certificate.
The common box must pass the original geometric test; the additional
check verifies every individual interval against its common box. -/
namespace DFlat.Flat.Pair
open Plane

noncomputable def containsBox (wide narrow : State) :=
  wide.word == narrow.word &&
  (List.range (5*wide.word.length+1)).all fun i =>
    wide.lo i ≤ narrow.lo i && narrow.hi i ≤ wide.hi i

theorem liftBox {wide narrow : State} {n e f} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x : Fin (n+1)} {F : Nat → Fin (n+1)}
    (h : containsBox wide narrow = true) (m : narrow.Realizes t x F) : wide.Realizes t x F := by
  simp only [containsBox,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨m.root,by rw [h.1];exact m.degree,?_,?_⟩
  · intro i le
    have b := h.2 i (List.mem_range.mpr (Nat.lt_succ_of_le le))
    have a := m.bounds i (by rw [← h.1];exact le)
    exact ⟨Nat.le_trans b.1 a.1,Nat.le_trans a.2 b.2⟩
  · rw [h.1];exact m.spin

noncomputable def fits (q p : Input) :=
  (p.2.1 == q.2.1 && p.2.2.2 == q.2.2.2) &&
  (containsBox q.1 p.1 && containsBox q.2.2.1 p.2.2.1)

theorem specialize {p q : Input} (ok : PairBlocked q) (h : fits q p = true) : PairBlocked p := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq] at h
  intro n e f G t x y F H a b uv vu
  rw [h.1.1] at uv
  rw [h.1.2] at vu
  exact ok t (liftBox h.2.1 a) (liftBox h.2.2 b) uv vu

noncomputable def confirms (choices : List Input) : List Input → Nat → Bool
  | [], _ => true
  | p::l,z =>
    match choices[z%512]? with
    | none => false
    | some q => fits q p && confirms choices l (z/512)

theorem certified {choices : List Input} (all : ∀ p ∈ choices, PairBlocked p)
    (ps : List Input) (code : Nat) (ok : confirms choices ps code = true) :
    ∀ p ∈ ps, PairBlocked p := by
  induction ps generalizing code with
  | nil => simp
  | cons p ps ih =>
    rw [confirms] at ok
    split at ok
    · contradiction
    next q e =>
      obtain ⟨f,r⟩ := Bool.and_eq_true_iff.mp ok
      intro x m
      rcases List.mem_cons.mp m with eq|m
      · subst x
        exact specialize (all q (List.mem_of_getElem? e)) f
      · exact ih _ r _ m

end DFlat.Flat.Pair

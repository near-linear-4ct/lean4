import RamSite
import RamBoolProbe

/-! Bounded incident-row tests branch on the recorded degree, then test
the darts in physical rotation order. -/

namespace DFlat.Ram.Local
open DFlat.Ram.Probe

variable {P : Site → Prop} {x : Node} {f : ∀ i : Site, D i → Bool}

theorem Vertex.low (h : Vertex P x) :
    Kn P (fun i => decide (((row i).incident (x i)).length ≤ 12)) :=
  Word.le h.size (Word.const 12 fun i _ => (Nat.lt_succ_self 12).trans i.big)

/-- The cases of a bounded row length use word comparisons with constants. -/
theorem Vertex.lengthPlan (h : Vertex P x)
    (low : ∀ i, P i → ((row i).incident (x i)).length ≤ 12) :
    Plan model (fun i n => ((row i).incident (x i)).length = n) P := by
  have go (k : ℕ) (hk : k ≤ 12) (Q : Site → Prop)
      (sub : ∀ i, Q i → P i)
      (bounded : ∀ i, Q i → ((row i).incident (x i)).length ≤ k) :
      Plan model (fun i n => ((row i).incident (x i)).length = n) Q := by
    induction k generalizing Q with
    | zero =>
      exact .leaf 0 (fun i hi => Nat.eq_zero_of_le_zero (bounded i hi))
    | succ k ih =>
      have value : Word model Q (fun _ => k + 1) :=
        Word.const (k + 1) fun i _ => by
          change k + 1 < 2^i.w
          have := i.big
          omega
      refine Known.branch (Word.eq (h.size.mono sub) value)
        (.leaf (k + 1) (fun i hi => of_decide_eq_true hi.2)) ?_
      apply ih (by omega) _ (fun i hi => sub i hi.1)
      intro i hi
      have := bounded i hi.1
      have := of_decide_eq_false hi.2
      omega
  exact go 12 le_rfl P (fun _ h => h) low

theorem Vertex.all (h : Vertex P x)
    (low : ∀ i, P i → ((row i).incident (x i)).length ≤ 12)
    (test : ∀ (Q : Site → Prop) (a : Arc), (∀ i, Q i → P i) →
      DartAt Q a → Kn Q (fun i => f i (a i))) :
    Kn P (fun i => ((row i).incident (x i)).all (f i)) := by
  apply Plan.bind (h.lengthPlan low)
  intro n
  refine (Known.all (List.range n) (f := fun i j => f i (atD i (x i) j))
    (fun j _ => test _ _ (fun _ hi => hi.1) ((h.dart j).mono fun _ hi => hi.1))).congr ?_
  intro i hi
  rw [row_eq i (x i) n hi.2, List.all_map]
  rfl

theorem Vertex.any (h : Vertex P x)
    (low : ∀ i, P i → ((row i).incident (x i)).length ≤ 12)
    (test : ∀ (Q : Site → Prop) (a : Arc), (∀ i, Q i → P i) →
      DartAt Q a → Kn Q (fun i => f i (a i))) :
    Kn P (fun i => ((row i).incident (x i)).any (f i)) := by
  apply Plan.bind (h.lengthPlan low)
  intro n
  refine (Known.any (List.range n) (f := fun i j => f i (atD i (x i) j))
    (fun j _ => test _ _ (fun _ hi => hi.1) ((h.dart j).mono fun _ hi => hi.1))).congr ?_
  intro i hi
  rw [row_eq i (x i) n hi.2, List.any_map]
  rfl

end DFlat.Ram.Local

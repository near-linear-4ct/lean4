import PlanLiteral
import PreparedCorners
namespace DFlat.Cartwheel.Minor
open Rules Rules.Wheel Flow
set_option maxHeartbeats 0

prepare_minor_plans

/-- The ordered plan lists for fixed endpoint degrees. -/
def selected : Nat → Nat → List PreparedPlan
  | 5, 5 => selected_plans% 5 5
  | 5, 6 => selected_plans% 5 6
  | 5, 7 => selected_plans% 5 7
  | 5, 8 => selected_plans% 5 8
  | 5, 9 => selected_plans% 5 9
  | 6, 5 => selected_plans% 6 5
  | 6, 6 => selected_plans% 6 6
  | 6, 7 => selected_plans% 6 7
  | 6, 8 => selected_plans% 6 8
  | 6, 9 => selected_plans% 6 9
  | 7, 5 => selected_plans% 7 5
  | 7, 6 => selected_plans% 7 6
  | 7, 7 => selected_plans% 7 7
  | 7, 8 => selected_plans% 7 8
  | 7, 9 => selected_plans% 7 9
  | 8, 5 => selected_plans% 8 5
  | 8, 6 => selected_plans% 8 6
  | 8, 7 => selected_plans% 8 7
  | 8, 8 => selected_plans% 8 8
  | 8, 9 => selected_plans% 8 9
  | 9, 5 => selected_plans% 9 5
  | 9, 6 => selected_plans% 9 6
  | 9, 7 => selected_plans% 9 7
  | 9, 8 => selected_plans% 9 8
  | 9, 9 => selected_plans% 9 9
  | _, _ => []
private theorem bounds : plans.all (fun p => (5 ≤ p.lo && p.hi ≤ 9) &&
    (5 ≤ p.targetLo && p.targetHi ≤ 9)) = true := by decide +kernel

private theorem eligible_bounds {x y : Nat} {p : Program} (hp : p ∈ plans)
    (h : eligible x y p = true) : 5 ≤ x ∧ x ≤ 9 ∧ 5 ≤ y ∧ y ≤ 9 := by
  have bp := List.all_eq_true.mp bounds p hp
  simp [eligible, Bool.and_eq_true, decide_eq_true_eq] at h bp
  omega

private theorem selected_eq_filter (x y : Nat) : (selected x y).map PreparedPlan.program = plans.filter (eligible x y) := by
  by_cases h : 5 ≤ x ∧ x ≤ 9 ∧ 5 ≤ y ∧ y ≤ 9
  · have ex : x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
    have ey : y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 := by omega
    rcases ex with rfl | rfl | rfl | rfl | rfl <;>
      rcases ey with rfl | rfl | rfl | rfl | rfl <;> rfl
  · have ef : plans.filter (eligible x y) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro p hp
      exact fun ht => h (eligible_bounds hp ht)
    rw [ef]
    unfold selected
    split <;> first | rfl | omega

def applySelected (out : Bool) (d : List Nat) (tri : Triples) (a b : Nat) :=
  let x := (d[a]?).getD 0
  let y := (d[b]?).getD 0
  (selected x y).filterMap fun p => p.execute (corner tri) out d tri a b

theorem applySelected_eq (out : Bool) (d : List Nat) (tri : Triples) (a b : Nat) :
    applySelected out d tri a b = applyAll out d tri a b plans := by
  have run_eq (ps : List PreparedPlan) :
      (ps.filterMap fun p => p.execute (corner tri) out d tri a b) =
        ((ps.map PreparedPlan.program).filterMap fun p =>
          (inspect out d tri p.faces (init a b) p.ops).map (Charge.mk p.weight)) := by
    simp [List.filterMap_map, Function.comp_def, PreparedPlan.correct]
  simp only [applySelected, run_eq, selected_eq_filter, applyAll]
  generalize plans = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.filter_cons,List.filterMap_cons]
    have eq : probe out d tri a b p =
        if eligible (d[a]?.getD 0) (d[b]?.getD 0) p then
          (inspect out d tri p.faces (init a b) p.ops).map (Charge.mk p.weight) else none := rfl
    cases h : eligible (d[a]?.getD 0) (d[b]?.getD 0) p <;> simp [eq,h,ih,List.filterMap_cons]

def applyFast (out : Bool) (word : List Nat) (a b : Nat) :=
  let d := word.length::word
  let tri := Fan.triangles word
  let x := (d[a]?).getD 0
  let y := (d[b]?).getD 0
  (selected x y).filterMap fun p => p.execute (fastCorner word) out d tri a b

theorem applyFast_eq (out : Bool) (word : List Nat) (a b : Nat) :
    applyFast out word a b = applyAll out (word.length::word) (Fan.triangles word) a b plans := by
  have lookup_eq : fastCorner word = corner (Fan.triangles word) := by
    funext a b back
    exact fastCorner_eq word a b back
  simp only [applyFast,lookup_eq,← applySelected_eq,applySelected]

end DFlat.Cartwheel.Minor

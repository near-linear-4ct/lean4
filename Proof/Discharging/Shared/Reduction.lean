import Low
import DFlat.Cycles.Chord
import DFlat.Cycles.Replacement
import DFlat.Cycles.FiveCost
import DFlat.Rules.Figure
import DFlat.Recurrence.Time
import DFlat.Simultaneous.Lookup

/-! Combining the finite catalogue with discharging. The exact remaining
assumptions are HighTransfers, LocalCenters and FlatChecks below. -/
namespace DFlat.Structure
open Plane Plane.Rotation Charge Charge.Graph Rules Simultaneous
variable {n e f : Nat} {G : Plane.Rotation n e f}

def chordless (G : Plane.Rotation n e f) : Object n e → Prop
  | .inl ds => G.Obstructing ds ∧ G.Chordless ds
  | .inr _ => False

theorem family_shorten (t : G.Triangulated)
    (many : linearFamily (support G) t.graph (t.graph.bounded (support G) (obstruction G))) :
    linearFamily (support G) t.graph (t.graph.bounded (support G) (chordless G)) := by
  classical
  obtain ⟨l,_,good,apart,big⟩ := many
  have exists_short (o : Object n e) : ∃ o', o ∈ l →
      chordless G o' ∧ (∃ x, support G o' x) ∧ ∀ x, support G o' x → support G o x := by
    by_cases h : o ∈ l
    · have obs := (good o h).1
      rcases o with ds|a
      · obtain ⟨p,ob,free,sub⟩ := Obstructing.shorten t (ds := ds) obs
        refine ⟨.inl p,fun _ => ⟨⟨ob,free⟩,?_,fun _ hx => sub hx⟩⟩
        have le := ob.1.length
        cases p with
        | nil => simp at le
        | cons d ds => exact ⟨G.tail d,by simp [support]⟩
      · exact False.elim obs
    · exact ⟨o,fun m => False.elim (h m)⟩
  let pick := fun o => Classical.choose (exists_short o)
  have spec (o) (m : o ∈ l) : chordless G (pick o) ∧ (∃ x, support G (pick o) x) ∧
      ∀ x, support G (pick o) x → support G o x := Classical.choose_spec (exists_short o) m
  have sep : (l.map pick).Pairwise (fun a b => t.graph.apart (support G a) (support G b)) := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ apart
    intro i j hi hj dis x y hx hy
    exact dis _ _ ((spec _ hi).2.2 _ hx) ((spec _ hj).2.2 _ hy)
  refine ⟨l.map pick,?_,?_,sep,by simpa using big⟩
  · apply List.Pairwise.imp_of_mem _ sep
    rintro i j hi _ dis rfl
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp hi
    obtain ⟨x,m⟩ := (spec _ h).2.1
    exact (dis x x m m).1 rfl
  · intro i hi
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp hi
    exact ⟨(spec _ h).1,fun x hx => (good _ h).2 x ((spec _ h).2.2 _ hx)⟩

abbrev found (G : Plane.Rotation n e f) :=
  hit (support G) (shortCycle G) (configuration G)

variable (t : G.Triangulated)
  (rim : Fin (n+1) → Fin (n+1) → Fin (n+1) → Prop)

structure HighTransfers : Prop where
  block : ∀ v u, u ∈ t.graph.nb v → 5 < phi t u v →
    Nonempty (Blocker t.graph (support G) (shortCycle G) (configuration G) v)
  firstFive : ∀ v, t.graph.degree v = 12 → ¬found G (t.graph.Ball v 2) →
    ∀ u ∈ t.graph.nb v, phi t u v = 5 → ∃ w ∈ t.graph.nb v, rim v u w ∧ t.graph.degree w = 5
  nextFive : ∀ v, t.graph.degree v = 12 → ¬found G (t.graph.Ball v 2) →
    ∀ u ∈ t.graph.nb v, ∀ w ∈ t.graph.nb v, rim v u w →
      t.graph.degree w = 5 → phi t w v = 5 → t.graph.degree u = 5

structure LocalCenters : Prop where
  allFive : ∀ v, t.graph.degree v = 12 → (∀ u ∈ t.graph.nb v, t.graph.degree u = 5) →
    found G (t.graph.Ball v 2)
  small : ∀ v, 5 ≤ t.graph.degree v → t.graph.degree v ≤ 6 →
    0 < t.graph.finalCharge (phi t) v → found G (t.graph.Ball v 2)
  medium : ∀ v, 7 ≤ t.graph.degree v → t.graph.degree v ≤ 11 →
    t.graph.U (t.graph.finalCharge (phi t)) v → found G (t.graph.Ball v 2)

variable {t rim}
  {gap : Fin (n+1) → Fin (n+1) → Fin (n+1) → Nat}
  {X : Fin (n+1) → Prop} {Tri : Fin (n+1) → Fin (n+1) → Fin (n+1) → Prop}

theorem combine_checks (a : HighTransfers t rim) (b : LocalCenters t) :
    t.graph.EdgeChecks (phi t) (support G) (shortCycle G) (configuration G) rim :=
  ⟨Rules.nonnegative t,fun x y _ => atMostEight t x y,a.block,a.firstFive,a.nextFive,
    b.allFive,low_single t,b.small,b.medium⟩

/-- Existence branch of 3.3 before making the configurations induced. -/
theorem packing (a : HighTransfers t rim) (b : LocalCenters t)
    (c : t.graph.FlatChecks (t.graph.finalCharge (phi t)) (found G) gap X Tri) :
    linearFamily (support G) t.graph (t.graph.bounded (support G) (shortCycle G)) ∨
    linearFamily (support G) t.graph (t.graph.bounded (support G) (configuration G)) :=
  linear_of_checks t.localTriangles t.euler (combine_checks a b) c

/-- Existence branch of 3.4, with chordless obstructions. -/
theorem extraction (a : HighTransfers t rim) (b : LocalCenters t)
    (c : t.graph.FlatChecks (t.graph.finalCharge (phi t)) (found G) gap X Tri) :
    linearFamily (support G) t.graph (t.graph.bounded (support G) (chordless G)) ∨
    linearFamily (support G) t.graph (t.graph.bounded (support G) (induced G)) :=
  (dichotomy t (combine_checks a b) c).imp_left (family_shorten t)

#print axioms packing
#print axioms extraction
#print axioms configuration_branch
#print axioms Rules.Rotation.figure8
#print axioms Cycles.pentagon_glue
#print axioms Cycles.square_glue
#print axioms Cycles.triangle_glue
#print axioms Cycles.Five.determine
#print axioms Cycles.Replacement.spec
#print axioms Simultaneous.lemma12_1
#print axioms Recurrence.time_bound
end DFlat.Structure

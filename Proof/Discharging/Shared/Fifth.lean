import Heavy
import FiveOrder
import DFlat.Rules.Rim
import DFlat.Rules.Five

namespace DFlat.Structure
open Plane Charge Graph Rules

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
  {x y : Fin (n+1)}

/-- Equality case with a map of one of the ten surviving directed rules.
The numerical bound and this lemma have no free discharging parameters. -/
theorem equal_five (t : G.Triangulated)
    (absent : ¬ found G (t.graph.Ball y 2)) (eq : phi t x y = 5) :
    ∃ p ∈ survivors, ∃ F, Glued t p x y F := by
  rcases five_copy t eq with ⟨p,F,i,m,usedAt,c⟩ | h
  · obtain ⟨b⟩ := localize_checked c (checked_five_orders usedAt c)
    obtain ⟨o,prop,ne,sub⟩ := b.object
    exact (absent ⟨o,prop.imp And.left And.left,ne,sub⟩).elim
  · exact h

theorem five_around (t : G.Triangulated) (deg : t.graph.degree y = 12)
    (absent : ¬ found G (t.graph.Ball y 2)) (eq : phi t x y = 5) :
    (∃ b, Rules.Rotation.Turn G y x b ∧ t.graph.degree b = 5) ∧
    (∃ a, Rules.Rotation.Turn G y a x ∧ t.graph.degree a = 5) := by
  obtain ⟨p,mem,F,glue⟩ := equal_five t absent eq
  exact rim_five mem glue deg

theorem high_transfers (t : G.Triangulated) : HighTransfers t (Rules.Rotation.Turn G) where
  block _ _ _ h := high_blocker t h
  firstFive := by
    intro y deg absent x _ eq
    obtain ⟨z,turn,dz⟩ := (five_around t deg absent eq).1
    exact ⟨z,(t.adjacency _ _).mpr (turn.again.choose_spec.edge),turn,dz⟩
  nextFive := by
    intro y deg absent x _ z _ turn _ eq
    obtain ⟨a,other,da⟩ := (five_around t deg absent eq).2
    rwa [Rules.Rotation.Turn.prev t turn other]

/-- Lemma 7.3. -/
theorem twelve (t : G.Triangulated) (deg : 12 ≤ t.graph.degree y)
    (pos : 0 ≤ t.graph.finalCharge (phi t) y) : found G (t.graph.Ball y 2) := by
  have r := high_transfers t
  apply large_vertex _ (Rules.Rotation.Turn G y) (Rules.nonnegative t) deg pos
    (fun absent x _ => lemma7_2_bound t x y absent)
  · intro absent x mem eq
    have d := saturated_twelve (Rules.nonnegative t) deg pos
      (fun x _ => lemma7_2_bound t x y absent)
    exact r.firstFive y d.1 absent x mem eq
  · intro absent
    have d := saturated_twelve (Rules.nonnegative t) deg pos
      (fun x _ => lemma7_2_bound t x y absent)
    exact r.nextFive y d.1 absent
  · exact all_five t y

structure Medium (t : G.Triangulated) : Prop where
  small : ∀ v, 5 ≤ t.graph.degree v → t.graph.degree v ≤ 6 →
    0 < t.graph.finalCharge (phi t) v → found G (t.graph.Ball v 2)
  medium : ∀ v, 7 ≤ t.graph.degree v → t.graph.degree v ≤ 11 →
    t.graph.U (t.graph.finalCharge (phi t)) v → found G (t.graph.Ball v 2)

variable {gap : Fin (n+1) → Fin (n+1) → Fin (n+1) → Nat}
  {X : Fin (n+1) → Prop} {Tri : Fin (n+1) → Fin (n+1) → Fin (n+1) → Prop}

theorem Medium.centers (b : Medium t) : LocalCenters t :=
  ⟨all_five t,b.small,b.medium⟩

theorem three_three (b : Medium t)
    (c : t.graph.FlatChecks (t.graph.finalCharge (phi t)) (found G) gap X Tri) :
    linearFamily (support G) t.graph (t.graph.bounded (support G) (shortCycle G)) ∨
    linearFamily (support G) t.graph (t.graph.bounded (support G) (configuration G)) :=
  packing (high_transfers t) b.centers c

theorem three_four (b : Medium t)
    (c : t.graph.FlatChecks (t.graph.finalCharge (phi t)) (found G) gap X Tri) :
    linearFamily (support G) t.graph (t.graph.bounded (support G) (chordless G)) ∨
    linearFamily (support G) t.graph (t.graph.bounded (support G) (induced G)) :=
  extraction (high_transfers t) b.centers c

#print axioms equal_five
#print axioms high_transfers
#print axioms twelve
#print axioms three_three
#print axioms three_four
end DFlat.Structure

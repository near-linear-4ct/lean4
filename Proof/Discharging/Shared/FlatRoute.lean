import HighCenters
import SingleUse
import FlatLast
import DFlat.Flat.Stage

/-! Alternative proof of the locality implication in §6. Five rounds
of comparing adjacent neighborhoods suffice. An overlapping pair is
tested using only the two complete rotations and shared corners.
Neither distinct second-ring labels nor the absence of obstructions
in the extended fringe is assumed. -/
namespace DFlat.Structure
open Plane Charge Charge.Graph Rules Flat Cartwheel

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x : Fin (n+1)}

def MinorCases (t : G.Triangulated) :=
  ∀ y, (t.graph.degree y = 7 ∨ t.graph.degree y = 8) →
    (0 < t.graph.finalCharge (phi t) y ∨
      (0 ≤ t.graph.finalCharge (phi t) y ∧ ∀ z ∈ t.graph.nb y, t.graph.degree z ≤ 6)) →
      found G (t.graph.Ball y 2)

def ThreeRounds :=
  ∀ {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x : Fin (n+1)}, Region t states x 5 → Region t pool3 x 2

theorem MinorCases.centers (small : MinorCases t) : LocalCenters t where
  allFive := all_five t
  small := small_positive t
  medium := by
    intro y lo hi active
    unfold Graph.U at active
    by_cases big : 9 ≤ t.graph.degree y
    · exact high_centers t big (by omega)
    · exact small y (by omega) (.inl (by omega))

/-- All vertices within seven steps have degree ≤ 8; only five layers
of zero charge are needed for a root of degree at least seven. -/
theorem flat_hub (small : MinorCases t) (s7 : Reports packs7) (s8 : Reports packs8)
    (test : ThreeRounds) (valid : ∀ s ∈ pool3, Edge.soundWord s.word = true)
    (high : 7 ≤ t.graph.degree x) (cap : t.graph.capped x 7 8)
    (zero : t.graph.zeroAt (t.graph.finalCharge (phi t)) x 5) :
    found G (t.graph.Near x 7) := by
  apply Classical.byContradiction
  intro no
  have all : Region t states x 5 := by
    intro y near highY
    have h : t.graph.capped y 2 8 := fun z p => cap z (near.join p)
    have lim := h y (.self _)
    have hd : t.graph.degree y = 7 ∨ t.graph.degree y = 8 := by omega
    have z := zero y near
    have absent : ¬found G (t.graph.Ball y 2) := fun found =>
      no (hit.mono (fun _ p => near.join p.1.near) found)
    have next : ∃ v ∈ t.graph.nb y, 7 ≤ t.graph.degree v := by
      apply Classical.byContradiction
      intro missing
      apply absent
      refine small _ hd (.inr ⟨by omega,?_⟩)
      exact fun v hv => Nat.le_of_not_gt (fun big => missing ⟨v,hv,big⟩)
    exact apply_reports s7 s8 t hd rfl h (by omega) next absent
  exact final_rounds valid t (fun f => no (hit.mono (fun _ p => p.mono (by decide)) f))
    (test all) high

/-- Add two layers to reach a vertex of degree seven or eight.
If there is none, Lemma 8.2 applies immediately. -/
theorem flat_nine (small : MinorCases t) (s7 : Reports packs7) (s8 : Reports packs8)
    (test : ThreeRounds) (valid : ∀ s ∈ pool3, Edge.soundWord s.word = true)
    (cap : t.graph.capped x 9 8)
    (zero : t.graph.zeroAt (t.graph.finalCharge (phi t)) x 7) :
    found G (t.graph.Near x 9) := by
  by_cases high : ∃ y, t.graph.Near x 2 y ∧ 7 ≤ t.graph.degree y
  · obtain ⟨y,near,hy⟩ := high
    exact hit.mono (fun _ q => near.join q)
      (flat_hub small s7 s8 test valid hy
        (fun z p => cap z (near.join p)) (fun z p => zero z (near.join p)))
  · have low : t.graph.capped x 2 6 :=
      fun y p => Nat.le_of_not_gt (fun d => high ⟨y,p,d⟩)
    exact hit.mono (fun _ p => p.mono (by decide)) (lemma8_2 t x low)

theorem local_family (small : MinorCases t) (s7 : Reports packs7) (s8 : Reports packs8)
    (test : ThreeRounds) (valid : ∀ s ∈ pool3, Edge.soundWord s.word = true) :
    LocalObjects (support G) t.graph (t.graph.finalCharge (phi t))
      (t.graph.bounded (support G) (shortCycle G))
      (t.graph.bounded (support G) (configuration G)) := by
  have edge := combine_checks (high_transfers t) small.centers
  constructor
  · exact fun v h => edge.active v (.inl h)
  · exact fun v d z => edge.active v (.inr ⟨z,d⟩)
  · intro v _ h
    have cap : t.graph.capped v 9 8 := fun u m => (h _ (m.mono (by decide))).1
    have zero : t.graph.zeroAt (t.graph.finalCharge (phi t)) v 7 :=
      fun u m => (h _ (m.mono (by decide))).2
    have close := flat_nine small s7 s8 test valid cap zero
    exact hit.mono (fun _ p => p.mono (by decide))
      (close.boundedOn (fun u m => Nat.le_trans (cap _ m) (by decide)))

theorem refine_family (t : G.Triangulated)
    (h : LocalObjects (support G) t.graph (t.graph.finalCharge (phi t))
      (t.graph.bounded (support G) (shortCycle G))
      (t.graph.bounded (support G) (configuration G))) :
    LocalObjects (support G) t.graph (t.graph.finalCharge (phi t))
      (t.graph.bounded (support G) (obstruction G))
      (t.graph.bounded (support G) (induced G)) := by
  have cyc : ∀ o, shortCycle G o → obstruction G o := by
    rintro (ds|_) m
    · exact m.1
    · exact False.elim m
  exact ⟨fun v p => hit.refine cyc (upgrade t) (h.positive v p),
    fun v d z => hit.refine cyc (upgrade t) (h.high v d z),
    fun v d p => hit.refine cyc (upgrade t) (h.flat v d p)⟩

end DFlat.Structure

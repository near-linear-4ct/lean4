import Grouped
import Assemble
import DFlat.Cartwheel.CoverWords9
import DFlat.Cartwheel.CoverWords10

namespace DFlat.Structure
open Cartwheel Rules Rules.Wheel Plane
variable {n e f : Nat} {G : Plane.Rotation n e f} {x : Fin (n+1)}

noncomputable def packs (d : Nat) := if d = 9 then packs9 else packs10

/-- The surviving degree word, in the numbering used by the local
certificates. Every entry numbered at least nine is clipped to nine. -/
theorem at_pack (t : G.Triangulated) {d} (choice : d=9 ∨ d=10)
    (deg : t.graph.degree x = d) (pos : 0 ≤ t.graph.finalCharge (phi t) x)
    (no : ¬ found G (t.graph.Ball x 2)) :
    ∃ v : Nat → Fin (n+1), Numbering t x d v ∧
    ∃ block ∈ packs d, (rim d).map (stamp t ∘ v) ∈ block := by
  obtain ⟨v,r,p,s,a,ha,b,hb,c,hc,m⟩ := grouped t choice deg pos no
  refine ⟨v,⟨r,p,s⟩,List.mem_flatten.mp ?_⟩
  rcases choice with rfl|rfl
  · exact covers9 ha hb hc m
  · exact covers10 ha hb hc m

theorem remaining_active_cases (t : G.Triangulated) (active : t.graph.U (t.graph.finalCharge (phi t)) x)
    (no : ¬ found G (t.graph.Ball x 2)) :
    ((t.graph.degree x = 7 ∨ t.graph.degree x = 8) ∧ 0 < t.graph.finalCharge (phi t) x) ∨
    ((t.graph.degree x = 9 ∨ t.graph.degree x = 10) ∧
     ∃ v : Nat → Fin (n+1), Numbering t x (t.graph.degree x) v ∧
       ∃ block ∈ packs (t.graph.degree x),
          (rim (t.graph.degree x)).map (stamp t ∘ v) ∈ block) := by
  have near : ¬ (t.graph.degree x ≤ 6 ∨ 11 ≤ t.graph.degree x) :=
    fun h => no (outside_middle t h active)
  unfold Charge.Graph.U at active
  by_cases d : t.graph.degree x ≤ 8
  · exact .inl ⟨by omega,by omega⟩
  · have b : t.graph.degree x = 9 ∨ t.graph.degree x = 10 := by omega
    exact .inr ⟨b,at_pack t b rfl (by omega) no⟩

#print axioms at_pack
#print axioms remaining_active_cases
end DFlat.Structure

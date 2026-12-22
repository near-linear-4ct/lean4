import MiddleGrouped
import DFlat.Cartwheel.CoverWords7
import DFlat.Cartwheel.CoverWords8

namespace DFlat.Structure
open Cartwheel Rules Rules.Wheel Plane
variable {n e f : Nat} {G : Plane.Rotation n e f} {x : Fin (n+1)}

noncomputable def middlePacks (d : Nat) := if d = 7 then packs7 else packs8

/-- The surviving degree word, in the numbering used by the local
certificates. Every entry numbered at least nine is clipped to nine. -/
theorem at_middle_pack (t : G.Triangulated) {d} (choice : d=7 ∨ d=8)
    (deg : t.graph.degree x = d)
    (no : ¬ found G (t.graph.Ball x 2)) :
    ∃ v : Nat → Fin (n+1), Numbering t x d v ∧
    ∃ block ∈ middlePacks d, (rim d).map (stamp t ∘ v) ∈ block := by
  obtain ⟨v,⟨r,p,s⟩,a,ha,b,hb,c,hc,m⟩ := middle_grouped t choice deg no
  refine ⟨v,⟨r,p,s⟩,List.mem_flatten.mp ?_⟩
  rcases choice with rfl|rfl
  · exact covers7 ha hb hc m
  · exact covers8 ha hb hc m

#print axioms at_middle_pack
end DFlat.Structure

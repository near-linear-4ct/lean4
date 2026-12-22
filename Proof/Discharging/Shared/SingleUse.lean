import SingleMeaning

namespace DFlat.Flat
open Cartwheel Tree Single Rules Rules.Wheel Plane Structure

def Reports (packs : List (List (List Nat))) :=
  ∀ block ∈ packs, Covered block

theorem reports {packs : List (List (List Nat))} (ok : Covered packs.flatten) : Reports packs :=
  fun block mem w hw => ok w (List.mem_flatten.mpr ⟨block,mem,hw⟩)

theorem Reports.join {a b} (first : Reports a) (second : Reports b) : Reports (a++b) :=
  fun w h => (List.mem_append.mp h).elim (first w) (second w)

theorem apply_reports (h7 : Reports packs7) (h8 : Reports packs8)
    {n e f d : Nat} {G : Plane.Rotation n e f} {x : Fin (n+1)} (t : G.Triangulated)
    (hd : d=7 ∨ d=8) (deg : t.graph.degree x = d) (cap : t.graph.capped x 2 8)
    (pos : 0 ≤ t.graph.finalCharge (phi t) x)
    (high : ∃ u ∈ t.graph.nb x, 7 ≤ t.graph.degree u)
    (absent : ¬found G (t.graph.Ball x 2)) : ∃ s ∈ states, ∃ F, s.Realizes t x F := by
  obtain ⟨v,numbered,block,hb,word⟩ := at_middle_pack t hd deg absent
  refine Single.at_chart t hd deg cap pos high absent numbered ?_ word
  rcases hd with rfl|rfl
  · exact h7 block hb
  exact h8 block hb

#print axioms apply_reports
end DFlat.Flat

import ElevenCases
import DFlat.Cartwheel.Middle

namespace DFlat.Structure
open Cartwheel Plane Rules Rules.Wheel
variable {n e f d : Nat} {G : Plane.Rotation n e f} {x : Fin (n+1)}

/-- In the absence of a local object we may use degree 5 as a lower
bound throughout the extended ball, including every second-ring slot. -/
theorem ext_min (t : G.Triangulated) (no : ¬found G (t.graph.Ball x 2))
    (y) (m : t.graph.Ext x 2 y) : 5 ≤ t.graph.degree y := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨i,u,_,app,_,sing⟩ := low_appearance t (show t.graph.degree y ≤ 4 by omega)
  refine no ⟨.inr (i,u),.inr app,⟨y,(sing y).mpr rfl⟩,?_⟩
  intro z hz
  rw [(sing z).mp hz]
  exact ⟨m,.inr (by omega)⟩

theorem middle_grouped (t : G.Triangulated) (choice : d=7 ∨ d=8)
    (deg : t.graph.degree x = d) (no : ¬found G (t.graph.Ball x 2)) :
    ∃ v : Nat → Fin (n+1), Numbering t x d v ∧
      ∃ a ∈ alphabet, ∃ b ∈ alphabet, ∃ c ∈ alphabet,
        (rim d).map (stamp t ∘ v) ∈ middleBucket d a b c := by
  obtain ⟨v,h,ok⟩ := normalize t (by omega) deg
  refine ⟨v,h,?_⟩
  have sub : (rim d).map (stamp t ∘ v) ⊆ alphabet := by
    intro z m
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
    have b := neighbor_min t no _ ((t.adjacency _ _).mp (h.2.1.mem_iff.mp (List.mem_map_of_mem hi)))
    exact letter (by unfold Function.comp stamp; omega) (Nat.min_le_right _ _)
  have size : ((rim d).map (stamp t ∘ v)).length = d := by simp [rim]
  generalize (rim d).map (stamp t ∘ v) = w at ok sub size ⊢
  obtain _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩ := w <;> simp only [List.length_cons,List.length_nil] at size
  · omega
  · omega
  · omega
  rw [List.cons_subset,List.cons_subset,List.cons_subset] at sub
  refine ⟨a,sub.1,b,sub.2.1,c,sub.2.2.1,List.mem_filter.mpr ⟨?_,ok⟩⟩
  exact List.mem_map.mpr ⟨l,by rw [show d-3=l.length by omega]; exact enumerates sub.2.2.2,rfl⟩

end DFlat.Structure

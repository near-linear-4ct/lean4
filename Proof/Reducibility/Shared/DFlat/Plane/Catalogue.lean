import DFlat.Plane.Small

/-! The part of Lemma 3.2 (D3) proved to date. Keep this finite list
explicit so that no unverified configurations can be inferred from it. -/
namespace DFlat
open Outside

theorem FaceReducible.weaken {g : Trace.Patch} {s t : Nat}
    (h : FaceReducible g s) (le : s ≤ t) : FaceReducible g t := by
  induction le with
  | refl => exact h
  | step _ ih =>
    intro k H a vs len face c hc
    obtain ⟨d,path,hd,he⟩ := ih H a vs len face c hc
    exact ⟨d,⟨c,Plane.Small.skip H c,hc,path⟩,hd,he⟩

def checkedPatches : List Trace.Patch :=
  [Plane.Small.triangle, Plane.Small.square,
   Examples.D0000.patch, Examples.D0001.patch, Examples.D0002.patch]

theorem checked_25 : ∀ g ∈ checkedPatches, FaceReducible g 25 := by
  intro g hg
  simp only [checkedPatches, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl
  · exact Plane.Small.degree_three.weaken (by decide)
  · exact Plane.Small.degree_four.weaken (by decide)
  · exact Examples.D0000.onFace.weaken (by decide)
  · exact Examples.D0001.onFace.weaken (by decide)
  · exact Examples.D0002.onFace.weaken (by decide)

end DFlat

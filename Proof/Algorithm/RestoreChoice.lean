import Restore

/-! The concrete selector of Structure.discover can also be used without
changing the chosen configuration family. Its count bound loses the same
factor of 247 as in Discovery.selection. -/
namespace DFlat.Structure.Restore
open Plane Plane.Rotation Outside Simultaneous

variable {n e f : Nat} {G : Rotation n e f}

private theorem unwrap {t : G.Triangulated} {l : List (Object n e)}
    (output : Discovery.Output G t (induced G) l) :
    ∃ xs : List (PlacementData n), l = xs.map Sum.inr ∧
      (∀ p ∈ xs, patchOK t p) ∧ Separated G xs := by
  obtain ⟨_,valid,pair,_⟩ := output
  let read : Object n e → PlacementData n := Sum.elim (fun _ => (0,fun _ => 0)) id
  have label (o) (m : o ∈ l) : Sum.inr (α:=List (Dart e)) (read o) = o := by
    cases o with
    | inl => exact False.elim (valid _ m).1
    | inr => rfl
  have support_eq (o) (m : o ∈ l) : patchSupport (read o) = support G o :=
    (congrArg (support G) (label o m))
  refine ⟨l.map read,?_,?_,?_⟩
  · rw [List.map_map]
    exact (List.map_congr_left label).trans (List.map_id l) |>.symm
  · intro p hp
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hp
    have appears := (valid _ ho).1
    rw [← label _ ho] at appears
    change Appears G (read o).1 (read o).2 ∧
      Reflects (catalogue (read o).1) G (read o).2 at appears
    exact ⟨appears.1,catalogue_d3 _,fun _ h => appears.1.degree_eq t h,
      fun a b ha hb => ⟨appears.2 a b ha hb,appears.1.map.edge a b ha hb⟩⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ pair
    intro a b ha hb apart
    rw [support_eq a ha,support_eq b hb]
    exact t.apart_iff.mp apart

/-- An exact factorization of the chosen list, not only an existential
claim about the size of a different list. -/
theorem selected (t : G.Triangulated) (rows : G.Rows) :
    Discovery.Output G t (chordless G) (Discovery.choose rows t) ∨
    ∃ xs : List (PlacementData n), Discovery.choose rows t = xs.map Sum.inr ∧
      (∀ a ∈ xs, patchOK t a) ∧ Separated G xs ∧
      n+1 ≤ (familyBound * 247) * xs.length ∧
      Recurrence.Branch (familyBound * 247) (n+1) [(remaining xs).length] ∧
      (familyBound * 247) * (remaining xs).length + (n+1) ≤ (familyBound * 247) * (n+1) ∧
      Restores G xs := by
  rcases discover t rows with good|h
  · exact .inl good
  obtain ⟨xs,eq,ok,sep⟩ := unwrap h
  have card := h.2.2.2
  rw [eq,List.length_map] at card
  exact .inr ⟨xs,eq,ok,sep,card,branch ok sep card⟩

#print axioms selected
end DFlat.Structure.Restore

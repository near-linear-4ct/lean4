import AllLevels
import DFlat.Structure.Catalogue
import DFlat.Plane.Family

namespace DFlat.Structure
open Plane Outside Simultaneous

/-- The recursive, exterior-independent D3 of Lemma 3.2, on all entries. -/
theorem catalogue_d3 (i : Fin 8202) : DReducible (catalogue i) 25 := by
  unfold catalogue
  split
  · exact AllD.Levels.d3 ⟨i.val,by assumption⟩
  split
  · exact Small.triangle_level.weaken (by decide)
  · exact Small.square_level.weaken (by decide)

theorem catalogue_game (i : Fin 8202) :
    Properties i.val (catalogue i) ∧ DReducible (catalogue i) 25 :=
  ⟨catalogue_properties i,catalogue_d3 i⟩

variable {n e f : Nat} {G : Rotation n e f}

theorem catalogue_restore (i : Fin 8202) {I a vs} (s : G.Spherical)
    (p : G.Occurrence I (catalogue i) a vs)
    {c} (hc : Coloring (delete G.H I) c) :
    ∃ d, Reaches (delete G.H I) 25 c d ∧ Coloring (delete G.H I) d ∧
      ∃ full, Coloring G.H full ∧ ∀ v, ¬ I v → full v = d v :=
  p.restore s (catalogue_properties i).diameter (catalogue_d3 i) hc

/-- Indices in the family name *occurrences*. Two occurrences may realize
the very same catalogue entry. No compatibility condition on different
rings is required. -/
theorem catalogue_family {α : Type} {xs : List α}
    {I : α → Fin (n+1) → Prop} {r : α → Ring (n+1)}
    (s : G.Spherical) (sep : G.NonTouching I xs)
    (p : ∀ i ∈ xs, G.Occurrence (I i) (r i).g (r i).a (r i).vs)
    (listed : ∀ i ∈ xs, ∃ j, (r i).g = catalogue j)
    {c} (hc : Coloring (remove G.H I xs) c) :
    ∃ d, Path (remove G.H I) r (25*scale*(xs.length.log2+1)) xs c [] d ∧ Coloring G.H d := by
  refine Rotation.restore_family s sep p ?_ ?_ hc
  · intro i hi
    obtain ⟨j,hj⟩ := listed i hi
    rw [hj]
    exact (catalogue_properties j).diameter
  · intro i hi
    obtain ⟨j,hj⟩ := listed i hi
    rw [hj]
    exact catalogue_d3 j

#print axioms catalogue_game
#print axioms catalogue_restore
#print axioms catalogue_family
end DFlat.Structure

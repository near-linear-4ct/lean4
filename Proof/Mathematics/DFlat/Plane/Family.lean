import DFlat.Plane.Strip
import DFlat.Simultaneous.Family

namespace DFlat.Plane.Rotation
open Outside Trace Structure Simultaneous
variable {n e f : Nat} {α : Type} {G : Rotation n e f}
    {I : α → Fin (n+1) → Prop} {xs : List α} {r : α → Ring (n+1)}

/-- The condition of §3 refers only to the vertices of the configurations,
not their rings. In particular the rings of two configurations may overlap. -/
def NonTouching (G : Rotation n e f) (I : α → Fin (n+1) → Prop) (xs : List α) :=
  ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ u v, I i u → I j v → u ≠ v ∧ ¬ G.H u v

theorem restore_family (sphere : G.Spherical) (sep : G.NonTouching I xs)
    (p : ∀ i ∈ xs, G.Occurrence (I i) (r i).g (r i).a (r i).vs)
    (diam : ∀ i ∈ xs, BoundedDiameter (r i).g 4)
    (red : ∀ i ∈ xs, DReducible (r i).g 25)
    {c} (hc : Coloring (remove G.H I xs) c) :
    ∃ d, Path (remove G.H I) r (25*scale*(xs.length.log2+1)) xs c [] d ∧ Coloring G.H d := by
  apply reinsert_many (fun i hi => (p i hi).place) _ _ red hc
  · intro i hi v hv j hj h
    by_cases eq : i = j
    · subst j
      exact (p i hi).place.outside v hv h
    obtain ⟨u,mem,edge⟩ := (p i hi).neighbor hv
    exact (sep i hi j hj eq u v mem h).2 edge
  · exact fun i hi => (p i hi).exterior sphere (diam i hi)

end DFlat.Plane.Rotation

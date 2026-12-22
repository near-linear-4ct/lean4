import Dichotomy
import DFlat.CutVertex.Total

/-! Counting form of Corollary 3.4, displaying the face, cut-vertex,
degree and reducibility conclusions together. -/
namespace DFlat.Structure
open Plane Orientation CutVertex
variable {n e f : Nat} {G : Plane.Rotation n e f}

def realized (t : G.Triangulated) (p : PlacementData n) : Prop :=
  let g := catalogue p.1
  let v := p.2
  let face := insideFace g (rows p.1)
  patchOK t p ∧ Z3 g ∧ (∀ x, Cut g x → TwoBlocks g x) ∧ Z5 g t v ∧
    ((∀ a b c, face a b c → G.Triangle (v a) (v b) (v c)) ∨
     (∀ a b c, face a b c → G.Triangle (v a) (v c) (v b)))

theorem structural (t : G.Triangulated) :
    Family t (fun ds => G.Obstructing ds ∧ G.Chordless ds)
      (fun ds x => x ∈ ds.map G.tail) ∨
    Family t (realized t) patchSupport := by
  rcases dichotomy_explicit t with cycles | ⟨l,num,items,pair⟩
  · exact .inl cycles
  · refine .inr ⟨l,num,?_,pair⟩
    intro p hp
    obtain ⟨ok,rest⟩ := items p hp
    exact ⟨⟨ok,z3 _,fun _ => twoBlocks _,z5 t ok.1,(z4 t ok.1).2⟩,rest⟩

#print axioms structural
end DFlat.Structure

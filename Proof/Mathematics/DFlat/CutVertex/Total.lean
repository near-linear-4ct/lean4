import DFlat.CutVertex.Catalogue
import DFlat.Orientation.Total

/-! Conditions (Z3) and (Z5) of arXiv:2603.24880v4, for all 8,202
labelled patches, with the ambient graph given by a triangular rotation. -/
namespace DFlat.CutVertex
open Structure Plane Orientation

/-- At most one cut vertex; its deletion leaves exactly two components
and its prescribed degree exceeds the internal degree by two. -/
theorem z3 (i : Fin 8202) : Z3 (catalogue i) :=
  (ensure i (Orientation.order i)).z3

/-- In particular, there are exactly two maximal blocks containing the
cut, even with the convention that single edges may be blocks. -/
theorem twoBlocks (i : Fin 8202) {x : Nat} (cut : Cut (catalogue i) x) :
    TwoBlocks (catalogue i) x :=
  blocks (catalogue_properties i).diameter (z3 i) cut

/-- Every realization has the prescribed degrees. At a cut the host
has exactly two additional neighbors, separated in the cyclic order. -/
theorem z5 {n e f : Nat} {G : Rotation n e f} {i : Fin 8202}
    {v : Nat → Fin (n+1)} (t : G.Triangulated) (p : Appears G i v) :
    Z5 (catalogue i) t v :=
  host t (ensure i (Orientation.order i)) p (Orientation.direction t p)

#print axioms z3
#print axioms twoBlocks
#print axioms z5
end DFlat.CutVertex

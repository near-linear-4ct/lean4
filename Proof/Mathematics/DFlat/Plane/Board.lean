import DFlat.Plane.Tile

/-! A boundary numbering for a simultaneous filling. The starting
vertex of a fan is at position zero. An original triangular face uses
kind 0. Nontriangular boundaries are chordless and vertex-disjoint. -/
namespace DFlat.Plane.Tile
variable {n e f : Nat}

structure Polygon (G : Rotation n e f) (j : Fin (f+1)) (k : Kind) where
  dart : Nat → Dart e
  onFace : ∀ i, i < rim k → G.face (dart i) = j
  onto : ∀ d, G.face d = j → ∃ i, i < rim k ∧ dart i = d
  next : ∀ i, i < rim k → G.step (dart i) = dart (successor k i)
  simple : ∀ i l, i < rim k → l < rim k → G.tail (dart i) = G.tail (dart l) → i = l
  free : ∀ i l, i < rim k → l < rim k →
    G.H (G.tail (dart i)) (G.tail (dart l)) → successor k i = l ∨ successor k l = i

structure Board (G : Rotation n e f) where
  kind : Fin (f+1) → Kind
  poly : ∀ j, Polygon G j (kind j)
  apart : ∀ j h, kind j ≠ 0 → kind h ≠ 0 → ∀ i l, i < rim (kind j) → l < rim (kind h) →
    G.tail ((poly j).dart i) = G.tail ((poly h).dart l) → j = h

end DFlat.Plane.Tile

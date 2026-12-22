import DFlat.Plane.Face

namespace DFlat.Plane.Rotation
variable {n e f : Nat}

/-- A walk of darts in the underlying graph. -/
def Walk (G : Rotation n e f) (u : Fin (n+1)) : List (Dart e) → Fin (n+1) → Prop
  | [], w => u = w
  | a::ds, w => G.tail a = u ∧ G.Walk (G.head a) ds w

structure Cycle (G : Rotation n e f) (ds : List (Dart e)) : Prop where
  length : 3 ≤ ds.length
  closed : ∃ u, G.Walk u ds u
  simple : (ds.map G.tail).Nodup

def off (G : Rotation n e f) (ds : List (Dart e)) (x : Fin (n+1)) :=
  x ∉ ds.map G.tail

def opposite (G : Rotation n e f) (a : Dart e) := G.head (G.step a)

end DFlat.Plane.Rotation

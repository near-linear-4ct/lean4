import DFlat.Plane.Rotation
namespace DFlat.Plane.Rotation
variable {n e f : Nat}

structure Simple (G : Rotation n e f) : Prop where
  noLoop : ∀ d, G.tail d ≠ G.head d
  unique : ∀ a b, G.tail a = G.tail b → G.head a = G.head b → a = b

structure Diagonal (G : Rotation n e f) (a : Dart e) : Prop where
  distinct : [a,G.step a,G.step (G.step a),G.step (G.step (G.step a))].Nodup
  ne : G.head a ≠ G.head (G.step (G.step a))
  fresh : ¬ G.H (G.head a) (G.head (G.step (G.step a)))

end DFlat.Plane.Rotation

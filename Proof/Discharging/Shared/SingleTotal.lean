import SingleDegree7
import SingleDegree8

namespace DFlat.Flat
open Plane Structure Rules

/-- A zero-charge hub of degree seven or eight with a heavy neighbor
matches one of the 29,969 residual patterns unless the two-ring ball
already contains the desired obstruction or reducible configuration. -/
theorem single {n e f d : Nat} {G : Plane.Rotation n e f} {x : Fin (n+1)}
    (t : G.Triangulated) (hd : d=7 ∨ d=8) (deg : t.graph.degree x = d)
    (cap : t.graph.capped x 2 8) (pos : 0 ≤ t.graph.finalCharge (phi t) x)
    (high : ∃ u ∈ t.graph.nb x, 7 ≤ t.graph.degree u)
    (absent : ¬found G (t.graph.Ball x 2)) : ∃ s ∈ states, ∃ F, s.Realizes t x F :=
  apply_reports grouped7 grouped8 t hd deg cap pos high absent

#print axioms single
end DFlat.Flat

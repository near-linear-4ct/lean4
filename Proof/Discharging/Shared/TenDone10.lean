import TenPack10
import NineAskedPack10_0

namespace DFlat.Structure
open Plane Rules Rules.Wheel Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000

variable {n e f : Nat} {G : Plane.Rotation n e f} {x : Fin (n+1)}

theorem ten (t : G.Triangulated)
    (deg : t.graph.degree x = 10) (pos : 0 ≤ t.graph.finalCharge (phi t) x) :
    found G (t.graph.Ball x 2) :=
  ten_from_safe asked10_0 asked10_1 asked10_2 asked10_3 asked10_4 asked10_5 asked10_6 asked10_7 asked10_8 asked10_9 asked10_10 asked10_11 asked10_12 asked10_13 asked10_14 asked10_15 asked10_16 asked10_17 asked10_18 asked10_19 asked10_20 asked10_21 asked10_22 asked10_23 asked10_24 asked10_25 asked10_26 asked10_27 asked10_28 asked10_29 asked10_30 t deg pos

#print axioms ten
end DFlat.Structure

import DFlat.Rules.Cover11
import DFlat.Rules.Marked

namespace DFlat.Rules
open Structure Plane
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem ready1437 : Ready catalogue pc1437 :=
  Cover.ready (c := proof1437) (by decide +kernel) (by decide +kernel)

theorem ready1438 : Ready catalogue pc1438 :=
  Cover.ready (c := proof1438) (by decide +kernel) (by decide +kernel)

theorem ready1455 : Ready catalogue pc1455 :=
  Cover.ready (c := proof1455) (by decide +kernel) (by decide +kernel)

theorem ready1488 : Ready catalogue pc1488 :=
  Cover.ready (c := proof1488) (by decide +kernel) (by decide +kernel)

theorem ready1520 : Ready catalogue pc1520 :=
  Cover.ready (c := proof1520) (by decide +kernel) (by decide +kernel)

theorem ready1553 : Ready catalogue pc1553 :=
  Cover.ready (c := proof1553) (by decide +kernel) (by decide +kernel)

theorem ready1585 : Ready catalogue pc1585 :=
  Cover.ready (c := proof1585) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

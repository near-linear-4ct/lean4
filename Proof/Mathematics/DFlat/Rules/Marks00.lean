import DFlat.Rules.Cover00
import DFlat.Rules.Marked

namespace DFlat.Rules
open Structure Plane
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem ready36 : Ready catalogue pc36 :=
  Cover.ready (c := proof36) (by decide +kernel) (by decide +kernel)

theorem ready52 : Ready catalogue pc52 :=
  Cover.ready (c := proof52) (by decide +kernel) (by decide +kernel)

theorem ready64 : Ready catalogue pc64 :=
  Cover.ready (c := proof64) (by decide +kernel) (by decide +kernel)

theorem ready70 : Ready catalogue pc70 :=
  Cover.ready (c := proof70) (by decide +kernel) (by decide +kernel)

theorem ready73 : Ready catalogue pc73 :=
  Cover.ready (c := proof73) (by decide +kernel) (by decide +kernel)

theorem ready96 : Ready catalogue pc96 :=
  Cover.ready (c := proof96) (by decide +kernel) (by decide +kernel)

theorem ready104 : Ready catalogue pc104 :=
  Cover.ready (c := proof104) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

import DFlat.Rules.Cover01
import DFlat.Rules.Marked

namespace DFlat.Rules
open Structure Plane
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem ready110 : Ready catalogue pc110 :=
  Cover.ready (c := proof110) (by decide +kernel) (by decide +kernel)

theorem ready113 : Ready catalogue pc113 :=
  Cover.ready (c := proof113) (by decide +kernel) (by decide +kernel)

theorem ready128 : Ready catalogue pc128 :=
  Cover.ready (c := proof128) (by decide +kernel) (by decide +kernel)

theorem ready134 : Ready catalogue pc134 :=
  Cover.ready (c := proof134) (by decide +kernel) (by decide +kernel)

theorem ready137 : Ready catalogue pc137 :=
  Cover.ready (c := proof137) (by decide +kernel) (by decide +kernel)

theorem ready146 : Ready catalogue pc146 :=
  Cover.ready (c := proof146) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

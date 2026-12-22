import DFlat.Rules.Cover03
import DFlat.Rules.Marked

namespace DFlat.Rules
open Structure Plane
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem ready196 : Ready catalogue pc196 :=
  Cover.ready (c := proof196) (by decide +kernel) (by decide +kernel)

theorem ready228 : Ready catalogue pc228 :=
  Cover.ready (c := proof228) (by decide +kernel) (by decide +kernel)

theorem ready244 : Ready catalogue pc244 :=
  Cover.ready (c := proof244) (by decide +kernel) (by decide +kernel)

theorem ready276 : Ready catalogue pc276 :=
  Cover.ready (c := proof276) (by decide +kernel) (by decide +kernel)

theorem ready292 : Ready catalogue pc292 :=
  Cover.ready (c := proof292) (by decide +kernel) (by decide +kernel)

theorem ready324 : Ready catalogue pc324 :=
  Cover.ready (c := proof324) (by decide +kernel) (by decide +kernel)

theorem ready340 : Ready catalogue pc340 :=
  Cover.ready (c := proof340) (by decide +kernel) (by decide +kernel)

theorem ready356 : Ready catalogue pc356 :=
  Cover.ready (c := proof356) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

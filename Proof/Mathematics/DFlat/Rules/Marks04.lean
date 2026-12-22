import DFlat.Rules.Cover04
import DFlat.Rules.Marked

namespace DFlat.Rules
open Structure Plane
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem ready396 : Ready catalogue pc396 :=
  Cover.ready (c := proof396) (by decide +kernel) (by decide +kernel)

theorem ready404 : Ready catalogue pc404 :=
  Cover.ready (c := proof404) (by decide +kernel) (by decide +kernel)

theorem ready420 : Ready catalogue pc420 :=
  Cover.ready (c := proof420) (by decide +kernel) (by decide +kernel)

theorem ready452 : Ready catalogue pc452 :=
  Cover.ready (c := proof452) (by decide +kernel) (by decide +kernel)

theorem ready468 : Ready catalogue pc468 :=
  Cover.ready (c := proof468) (by decide +kernel) (by decide +kernel)

theorem ready484 : Ready catalogue pc484 :=
  Cover.ready (c := proof484) (by decide +kernel) (by decide +kernel)

theorem ready500 : Ready catalogue pc500 :=
  Cover.ready (c := proof500) (by decide +kernel) (by decide +kernel)

theorem ready563 : Ready catalogue pc563 :=
  Cover.ready (c := proof563) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

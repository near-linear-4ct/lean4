import DFlat.Rules.Cover06
import DFlat.Rules.Marked

namespace DFlat.Rules
open Structure Plane
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem ready865 : Ready catalogue pc865 :=
  Cover.ready (c := proof865) (by decide +kernel) (by decide +kernel)

theorem ready883 : Ready catalogue pc883 :=
  Cover.ready (c := proof883) (by decide +kernel) (by decide +kernel)

theorem ready891 : Ready catalogue pc891 :=
  Cover.ready (c := proof891) (by decide +kernel) (by decide +kernel)

theorem ready895 : Ready catalogue pc895 :=
  Cover.ready (c := proof895) (by decide +kernel) (by decide +kernel)

theorem ready897 : Ready catalogue pc897 :=
  Cover.ready (c := proof897) (by decide +kernel) (by decide +kernel)

theorem ready898 : Ready catalogue pc898 :=
  Cover.ready (c := proof898) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

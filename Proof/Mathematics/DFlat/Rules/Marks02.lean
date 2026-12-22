import DFlat.Rules.Cover02
import DFlat.Rules.Marked

namespace DFlat.Rules
open Structure Plane
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem ready149 : Ready catalogue pc149 :=
  Cover.ready (c := proof149) (by decide +kernel) (by decide +kernel)

theorem ready155 : Ready catalogue pc155 :=
  Cover.ready (c := proof155) (by decide +kernel) (by decide +kernel)

theorem ready162 : Ready catalogue pc162 :=
  Cover.ready (c := proof162) (by decide +kernel) (by decide +kernel)

theorem ready163 : Ready catalogue pc163 :=
  Cover.ready (c := proof163) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

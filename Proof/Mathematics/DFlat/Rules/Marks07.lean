import DFlat.Rules.Cover07
import DFlat.Rules.Marked

namespace DFlat.Rules
open Structure Plane
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem ready919 : Ready catalogue pc919 :=
  Cover.ready (c := proof919) (by decide +kernel) (by decide +kernel)

theorem ready991 : Ready catalogue pc991 :=
  Cover.ready (c := proof991) (by decide +kernel) (by decide +kernel)

theorem ready1031 : Ready catalogue pc1031 :=
  Cover.ready (c := proof1031) (by decide +kernel) (by decide +kernel)

theorem ready1039 : Ready catalogue pc1039 :=
  Cover.ready (c := proof1039) (by decide +kernel) (by decide +kernel)

theorem ready1083 : Ready catalogue pc1083 :=
  Cover.ready (c := proof1083) (by decide +kernel) (by decide +kernel)

theorem ready1123 : Ready catalogue pc1123 :=
  Cover.ready (c := proof1123) (by decide +kernel) (by decide +kernel)

theorem ready1131 : Ready catalogue pc1131 :=
  Cover.ready (c := proof1131) (by decide +kernel) (by decide +kernel)

theorem ready1207 : Ready catalogue pc1207 :=
  Cover.ready (c := proof1207) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

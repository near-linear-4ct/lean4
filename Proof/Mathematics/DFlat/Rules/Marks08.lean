import DFlat.Rules.Cover08
import DFlat.Rules.Marked

namespace DFlat.Rules
open Structure Plane
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem ready1227 : Ready catalogue pc1227 :=
  Cover.ready (c := proof1227) (by decide +kernel) (by decide +kernel)

theorem ready1255 : Ready catalogue pc1255 :=
  Cover.ready (c := proof1255) (by decide +kernel) (by decide +kernel)

theorem ready1263 : Ready catalogue pc1263 :=
  Cover.ready (c := proof1263) (by decide +kernel) (by decide +kernel)

theorem ready1267 : Ready catalogue pc1267 :=
  Cover.ready (c := proof1267) (by decide +kernel) (by decide +kernel)

theorem ready1269 : Ready catalogue pc1269 :=
  Cover.ready (c := proof1269) (by decide +kernel) (by decide +kernel)

theorem ready1270 : Ready catalogue pc1270 :=
  Cover.ready (c := proof1270) (by decide +kernel) (by decide +kernel)

theorem ready1291 : Ready catalogue pc1291 :=
  Cover.ready (c := proof1291) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

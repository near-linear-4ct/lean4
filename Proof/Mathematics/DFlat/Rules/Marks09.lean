import DFlat.Rules.Cover09
import DFlat.Rules.Marked

namespace DFlat.Rules
open Structure Plane
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem ready1299 : Ready catalogue pc1299 :=
  Cover.ready (c := proof1299) (by decide +kernel) (by decide +kernel)

theorem ready1303 : Ready catalogue pc1303 :=
  Cover.ready (c := proof1303) (by decide +kernel) (by decide +kernel)

theorem ready1305 : Ready catalogue pc1305 :=
  Cover.ready (c := proof1305) (by decide +kernel) (by decide +kernel)

theorem ready1306 : Ready catalogue pc1306 :=
  Cover.ready (c := proof1306) (by decide +kernel) (by decide +kernel)

theorem ready1339 : Ready catalogue pc1339 :=
  Cover.ready (c := proof1339) (by decide +kernel) (by decide +kernel)

theorem ready1359 : Ready catalogue pc1359 :=
  Cover.ready (c := proof1359) (by decide +kernel) (by decide +kernel)

theorem ready1387 : Ready catalogue pc1387 :=
  Cover.ready (c := proof1387) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

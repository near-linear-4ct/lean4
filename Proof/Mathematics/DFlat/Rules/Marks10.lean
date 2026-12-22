import DFlat.Rules.Cover10
import DFlat.Rules.Marked

namespace DFlat.Rules
open Structure Plane
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem ready1395 : Ready catalogue pc1395 :=
  Cover.ready (c := proof1395) (by decide +kernel) (by decide +kernel)

theorem ready1399 : Ready catalogue pc1399 :=
  Cover.ready (c := proof1399) (by decide +kernel) (by decide +kernel)

theorem ready1401 : Ready catalogue pc1401 :=
  Cover.ready (c := proof1401) (by decide +kernel) (by decide +kernel)

theorem ready1402 : Ready catalogue pc1402 :=
  Cover.ready (c := proof1402) (by decide +kernel) (by decide +kernel)

theorem ready1423 : Ready catalogue pc1423 :=
  Cover.ready (c := proof1423) (by decide +kernel) (by decide +kernel)

theorem ready1431 : Ready catalogue pc1431 :=
  Cover.ready (c := proof1431) (by decide +kernel) (by decide +kernel)

theorem ready1435 : Ready catalogue pc1435 :=
  Cover.ready (c := proof1435) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

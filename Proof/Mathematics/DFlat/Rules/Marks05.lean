import DFlat.Rules.Cover05
import DFlat.Rules.Marked

namespace DFlat.Rules
open Structure Plane
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem ready603 : Ready catalogue pc603 :=
  Cover.ready (c := proof603) (by decide +kernel) (by decide +kernel)

theorem ready635 : Ready catalogue pc635 :=
  Cover.ready (c := proof635) (by decide +kernel) (by decide +kernel)

theorem ready795 : Ready catalogue pc795 :=
  Cover.ready (c := proof795) (by decide +kernel) (by decide +kernel)

theorem ready813 : Ready catalogue pc813 :=
  Cover.ready (c := proof813) (by decide +kernel) (by decide +kernel)

theorem ready821 : Ready catalogue pc821 :=
  Cover.ready (c := proof821) (by decide +kernel) (by decide +kernel)

theorem ready825 : Ready catalogue pc825 :=
  Cover.ready (c := proof825) (by decide +kernel) (by decide +kernel)

theorem ready827 : Ready catalogue pc827 :=
  Cover.ready (c := proof827) (by decide +kernel) (by decide +kernel)

theorem ready828 : Ready catalogue pc828 :=
  Cover.ready (c := proof828) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

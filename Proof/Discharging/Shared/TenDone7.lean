import TenLink7_0
import TenLink7_1
import TenLink7_2
import TenLink7_3
import TenLink7_4
import TenLink7_5
import TenLink7_6
import TenLink7_7
import TenLink7_8
import TenLink7_9
import TenLink7_10

namespace DFlat.Structure
open Cartwheel Tree Rules
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem seven {n e f : Nat} {G : Plane.Rotation n e f} {x : Fin (n+1)}
    (t : G.Triangulated) (deg : t.graph.degree x = 7)
    (pos : 0 < t.graph.finalCharge (phi t) x ∨
      (0 ≤ t.graph.finalCharge (phi t) x ∧ ∀ y ∈ t.graph.nb x, t.graph.degree y ≤ 6)) :
    found G (t.graph.Ball x 2) := by
  have h : ∀ w ∈ packs7.flatten, Impossible w := (appendChecked (appendChecked (appendChecked (net7_0) (net7_1)) (appendChecked (net7_2) (appendChecked (net7_3) (net7_4)))) (appendChecked (appendChecked (net7_5) (appendChecked (net7_6) (net7_7))) (appendChecked (net7_8) (appendChecked (net7_9) (net7_10)))))
  exact middle_of_checked (d:=7) h t (.inl rfl) deg pos

#print axioms seven
end DFlat.Structure

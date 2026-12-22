import TenLink8_0
import TenLink8_1
import TenLink8_2
import TenLink8_3
import TenLink8_4
import TenLink8_5
import TenLink8_6
import TenLink8_7
import TenLink8_8
import TenLink8_9
import TenLink8_10
import TenLink8_11
import TenLink8_12
import TenLink8_13
import TenLink8_14
import TenLink8_15
import TenLink8_16
import TenLink8_17
import TenLink8_18
import TenLink8_19
import TenLink8_20
import TenLink8_21
import TenLink8_22
import TenLink8_23
import TenLink8_24
import TenLink8_25
import TenLink8_26
import TenLink8_27
import TenLink8_28
import TenLink8_29
import TenLink8_30
import TenLink8_31
import TenLink8_32
import TenLink8_33
import TenLink8_34
import TenLink8_35
import TenLink8_36
import TenLink8_37
import TenLink8_38
import TenLink8_39
import TenLink8_40
import TenLink8_41
import TenLink8_42
import TenLink8_43
import TenLink8_44
import TenLink8_45
import TenLink8_46
import TenLink8_47

namespace DFlat.Structure
open Cartwheel Tree Rules
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem eight {n e f : Nat} {G : Plane.Rotation n e f} {x : Fin (n+1)}
    (t : G.Triangulated) (deg : t.graph.degree x = 8)
    (pos : 0 < t.graph.finalCharge (phi t) x ∨
      (0 ≤ t.graph.finalCharge (phi t) x ∧ ∀ y ∈ t.graph.nb x, t.graph.degree y ≤ 6)) :
    found G (t.graph.Ball x 2) := by
  have h : ∀ w ∈ packs8.flatten, Impossible w := (appendChecked (appendChecked (appendChecked (appendChecked (appendChecked (net8_0) (appendChecked (net8_1) (net8_2))) (appendChecked (net8_3) (appendChecked (net8_4) (net8_5)))) (appendChecked (appendChecked (net8_6) (appendChecked (net8_7) (net8_8))) (appendChecked (net8_9) (appendChecked (net8_10) (net8_11))))) (appendChecked (appendChecked (appendChecked (net8_12) (appendChecked (net8_13) (net8_14))) (appendChecked (net8_15) (appendChecked (net8_16) (net8_17)))) (appendChecked (appendChecked (net8_18) (appendChecked (net8_19) (net8_20))) (appendChecked (net8_21) (appendChecked (net8_22) (net8_23)))))) (appendChecked (appendChecked (appendChecked (appendChecked (net8_24) (appendChecked (net8_25) (net8_26))) (appendChecked (net8_27) (appendChecked (net8_28) (net8_29)))) (appendChecked (appendChecked (net8_30) (appendChecked (net8_31) (net8_32))) (appendChecked (net8_33) (appendChecked (net8_34) (net8_35))))) (appendChecked (appendChecked (appendChecked (net8_36) (appendChecked (net8_37) (net8_38))) (appendChecked (net8_39) (appendChecked (net8_40) (net8_41)))) (appendChecked (appendChecked (net8_42) (appendChecked (net8_43) (net8_44))) (appendChecked (net8_45) (appendChecked (net8_46) (net8_47)))))))
  exact middle_of_checked (d:=8) h t (.inr rfl) deg pos

#print axioms eight
end DFlat.Structure

import TenBalance
import TenNet8_0
import NineAskedPack8_0
import TenNet8_1
import TenNet8_2
import TenNet8_3
import TenNet8_4
import TenNet8_5
import TenNet8_6
import TenNet8_7
import TenNet8_8
import TenNet8_9
import TenNet8_10
import TenNet8_11
import TenNet8_12
import TenNet8_13
import TenNet8_14
import TenNet8_15
import TenNet8_16
import TenNet8_17
import TenNet8_18
import TenNet8_19
import TenNet8_20
import TenNet8_21
import TenNet8_22
import TenNet8_23
import TenNet8_24
import TenNet8_25
import TenNet8_26
import TenNet8_27
import TenNet8_28
import TenNet8_29
import TenNet8_30
import TenNet8_31

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_0 : List (List (List Nat)) := [pack8_0,pack8_1,pack8_2,pack8_3,pack8_4,pack8_5,pack8_6,pack8_7,pack8_8,pack8_9,pack8_10,pack8_11,pack8_12,pack8_13,pack8_14,pack8_15,pack8_16,pack8_17,pack8_18,pack8_19,pack8_20,pack8_21,pack8_22,pack8_23,pack8_24,pack8_25,pack8_26,pack8_27,pack8_28,pack8_29,pack8_30,pack8_31]

theorem net8_0 : ∀ w ∈ cluster8_0.flatten, Impossible w :=
    (netCons (netChecked asked8_0 verified8_0)
    (netCons (netChecked asked8_1 verified8_1)
    (netCons (netChecked asked8_2 verified8_2)
    (netCons (netChecked asked8_3 verified8_3)
    (netCons (netChecked asked8_4 verified8_4)
    (netCons (netChecked asked8_5 verified8_5)
    (netCons (netChecked asked8_6 verified8_6)
    (netCons (netChecked asked8_7 verified8_7)
    (netCons (netChecked asked8_8 verified8_8)
    (netCons (netChecked asked8_9 verified8_9)
    (netCons (netChecked asked8_10 verified8_10)
    (netCons (netChecked asked8_11 verified8_11)
    (netCons (netChecked asked8_12 verified8_12)
    (netCons (netChecked asked8_13 verified8_13)
    (netCons (netChecked asked8_14 verified8_14)
    (netCons (netChecked asked8_15 verified8_15)
    (netCons (netChecked asked8_16 verified8_16)
    (netCons (netChecked asked8_17 verified8_17)
    (netCons (netChecked asked8_18 verified8_18)
    (netCons (netChecked asked8_19 verified8_19)
    (netCons (netChecked asked8_20 verified8_20)
    (netCons (netChecked asked8_21 verified8_21)
    (netCons (netChecked asked8_22 verified8_22)
    (netCons (netChecked asked8_23 verified8_23)
    (netCons (netChecked asked8_24 verified8_24)
    (netCons (netChecked asked8_25 verified8_25)
    (netCons (netChecked asked8_26 verified8_26)
    (netCons (netChecked asked8_27 verified8_27)
    (netCons (netChecked asked8_28 verified8_28)
    (netCons (netChecked asked8_29 verified8_29)
    (netCons (netChecked asked8_30 verified8_30)
    (netCons (netChecked asked8_31 verified8_31)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

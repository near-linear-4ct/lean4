import TenBalance
import TenNet8_32
import NineAskedPack8_1
import TenNet8_33
import TenNet8_34
import TenNet8_35
import TenNet8_36
import TenNet8_37
import TenNet8_38
import TenNet8_39
import TenNet8_40
import TenNet8_41
import TenNet8_42
import TenNet8_43
import TenNet8_44
import TenNet8_45
import TenNet8_46
import TenNet8_47
import TenNet8_48
import TenNet8_49
import TenNet8_50
import TenNet8_51
import TenNet8_52
import TenNet8_53
import TenNet8_54
import TenNet8_55
import TenNet8_56
import TenNet8_57
import TenNet8_58
import TenNet8_59
import TenNet8_60
import TenNet8_61
import TenNet8_62
import TenNet8_63

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_1 : List (List (List Nat)) := [pack8_32,pack8_33,pack8_34,pack8_35,pack8_36,pack8_37,pack8_38,pack8_39,pack8_40,pack8_41,pack8_42,pack8_43,pack8_44,pack8_45,pack8_46,pack8_47,pack8_48,pack8_49,pack8_50,pack8_51,pack8_52,pack8_53,pack8_54,pack8_55,pack8_56,pack8_57,pack8_58,pack8_59,pack8_60,pack8_61,pack8_62,pack8_63]

theorem net8_1 : ∀ w ∈ cluster8_1.flatten, Impossible w :=
    (netCons (netChecked asked8_32 verified8_32)
    (netCons (netChecked asked8_33 verified8_33)
    (netCons (netChecked asked8_34 verified8_34)
    (netCons (netChecked asked8_35 verified8_35)
    (netCons (netChecked asked8_36 verified8_36)
    (netCons (netChecked asked8_37 verified8_37)
    (netCons (netChecked asked8_38 verified8_38)
    (netCons (netChecked asked8_39 verified8_39)
    (netCons (netChecked asked8_40 verified8_40)
    (netCons (netChecked asked8_41 verified8_41)
    (netCons (netChecked asked8_42 verified8_42)
    (netCons (netChecked asked8_43 verified8_43)
    (netCons (netChecked asked8_44 verified8_44)
    (netCons (netChecked asked8_45 verified8_45)
    (netCons (netChecked asked8_46 verified8_46)
    (netCons (netChecked asked8_47 verified8_47)
    (netCons (netChecked asked8_48 verified8_48)
    (netCons (netChecked asked8_49 verified8_49)
    (netCons (netChecked asked8_50 verified8_50)
    (netCons (netChecked asked8_51 verified8_51)
    (netCons (netChecked asked8_52 verified8_52)
    (netCons (netChecked asked8_53 verified8_53)
    (netCons (netChecked asked8_54 verified8_54)
    (netCons (netChecked asked8_55 verified8_55)
    (netCons (netChecked asked8_56 verified8_56)
    (netCons (netChecked asked8_57 verified8_57)
    (netCons (netChecked asked8_58 verified8_58)
    (netCons (netChecked asked8_59 verified8_59)
    (netCons (netChecked asked8_60 verified8_60)
    (netCons (netChecked asked8_61 verified8_61)
    (netCons (netChecked asked8_62 verified8_62)
    (netCons (netChecked asked8_63 verified8_63)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

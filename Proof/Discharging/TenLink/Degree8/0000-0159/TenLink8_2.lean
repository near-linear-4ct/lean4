import TenBalance
import TenNet8_64
import NineAskedPack8_2
import TenNet8_65
import TenNet8_66
import TenNet8_67
import TenNet8_68
import TenNet8_69
import TenNet8_70
import TenNet8_71
import TenNet8_72
import TenNet8_73
import TenNet8_74
import TenNet8_75
import TenNet8_76
import TenNet8_77
import TenNet8_78
import TenNet8_79
import TenNet8_80
import TenNet8_81
import TenNet8_82
import TenNet8_83
import TenNet8_84
import TenNet8_85
import TenNet8_86
import TenNet8_87
import TenNet8_88
import TenNet8_89
import TenNet8_90
import TenNet8_91
import TenNet8_92
import TenNet8_93
import TenNet8_94
import TenNet8_95

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_2 : List (List (List Nat)) := [pack8_64,pack8_65,pack8_66,pack8_67,pack8_68,pack8_69,pack8_70,pack8_71,pack8_72,pack8_73,pack8_74,pack8_75,pack8_76,pack8_77,pack8_78,pack8_79,pack8_80,pack8_81,pack8_82,pack8_83,pack8_84,pack8_85,pack8_86,pack8_87,pack8_88,pack8_89,pack8_90,pack8_91,pack8_92,pack8_93,pack8_94,pack8_95]

theorem net8_2 : ∀ w ∈ cluster8_2.flatten, Impossible w :=
    (netCons (netChecked asked8_64 verified8_64)
    (netCons (netChecked asked8_65 verified8_65)
    (netCons (netChecked asked8_66 verified8_66)
    (netCons (netChecked asked8_67 verified8_67)
    (netCons (netChecked asked8_68 verified8_68)
    (netCons (netChecked asked8_69 verified8_69)
    (netCons (netChecked asked8_70 verified8_70)
    (netCons (netChecked asked8_71 verified8_71)
    (netCons (netChecked asked8_72 verified8_72)
    (netCons (netChecked asked8_73 verified8_73)
    (netCons (netChecked asked8_74 verified8_74)
    (netCons (netChecked asked8_75 verified8_75)
    (netCons (netChecked asked8_76 verified8_76)
    (netCons (netChecked asked8_77 verified8_77)
    (netCons (netChecked asked8_78 verified8_78)
    (netCons (netChecked asked8_79 verified8_79)
    (netCons (netChecked asked8_80 verified8_80)
    (netCons (netChecked asked8_81 verified8_81)
    (netCons (netChecked asked8_82 verified8_82)
    (netCons (netChecked asked8_83 verified8_83)
    (netCons (netChecked asked8_84 verified8_84)
    (netCons (netChecked asked8_85 verified8_85)
    (netCons (netChecked asked8_86 verified8_86)
    (netCons (netChecked asked8_87 verified8_87)
    (netCons (netChecked asked8_88 verified8_88)
    (netCons (netChecked asked8_89 verified8_89)
    (netCons (netChecked asked8_90 verified8_90)
    (netCons (netChecked asked8_91 verified8_91)
    (netCons (netChecked asked8_92 verified8_92)
    (netCons (netChecked asked8_93 verified8_93)
    (netCons (netChecked asked8_94 verified8_94)
    (netCons (netChecked asked8_95 verified8_95)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

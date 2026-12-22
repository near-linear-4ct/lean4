import TenBalance
import TenNet8_96
import NineAskedPack8_3
import TenNet8_97
import TenNet8_98
import TenNet8_99
import TenNet8_100
import TenNet8_101
import TenNet8_102
import TenNet8_103
import TenNet8_104
import TenNet8_105
import TenNet8_106
import TenNet8_107
import TenNet8_108
import TenNet8_109
import TenNet8_110
import TenNet8_111
import TenNet8_112
import TenNet8_113
import TenNet8_114
import TenNet8_115
import TenNet8_116
import TenNet8_117
import TenNet8_118
import TenNet8_119
import TenNet8_120
import TenNet8_121
import TenNet8_122
import TenNet8_123
import TenNet8_124
import TenNet8_125
import TenNet8_126
import TenNet8_127

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_3 : List (List (List Nat)) := [pack8_96,pack8_97,pack8_98,pack8_99,pack8_100,pack8_101,pack8_102,pack8_103,pack8_104,pack8_105,pack8_106,pack8_107,pack8_108,pack8_109,pack8_110,pack8_111,pack8_112,pack8_113,pack8_114,pack8_115,pack8_116,pack8_117,pack8_118,pack8_119,pack8_120,pack8_121,pack8_122,pack8_123,pack8_124,pack8_125,pack8_126,pack8_127]

theorem net8_3 : ∀ w ∈ cluster8_3.flatten, Impossible w :=
    (netCons (netChecked asked8_96 verified8_96)
    (netCons (netChecked asked8_97 verified8_97)
    (netCons (netChecked asked8_98 verified8_98)
    (netCons (netChecked asked8_99 verified8_99)
    (netCons (netChecked asked8_100 verified8_100)
    (netCons (netChecked asked8_101 verified8_101)
    (netCons (netChecked asked8_102 verified8_102)
    (netCons (netChecked asked8_103 verified8_103)
    (netCons (netChecked asked8_104 verified8_104)
    (netCons (netChecked asked8_105 verified8_105)
    (netCons (netChecked asked8_106 verified8_106)
    (netCons (netChecked asked8_107 verified8_107)
    (netCons (netChecked asked8_108 verified8_108)
    (netCons (netChecked asked8_109 verified8_109)
    (netCons (netChecked asked8_110 verified8_110)
    (netCons (netChecked asked8_111 verified8_111)
    (netCons (netChecked asked8_112 verified8_112)
    (netCons (netChecked asked8_113 verified8_113)
    (netCons (netChecked asked8_114 verified8_114)
    (netCons (netChecked asked8_115 verified8_115)
    (netCons (netChecked asked8_116 verified8_116)
    (netCons (netChecked asked8_117 verified8_117)
    (netCons (netChecked asked8_118 verified8_118)
    (netCons (netChecked asked8_119 verified8_119)
    (netCons (netChecked asked8_120 verified8_120)
    (netCons (netChecked asked8_121 verified8_121)
    (netCons (netChecked asked8_122 verified8_122)
    (netCons (netChecked asked8_123 verified8_123)
    (netCons (netChecked asked8_124 verified8_124)
    (netCons (netChecked asked8_125 verified8_125)
    (netCons (netChecked asked8_126 verified8_126)
    (netCons (netChecked asked8_127 verified8_127)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

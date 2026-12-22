import TenBalance
import TenNet8_128
import NineAskedPack8_4
import TenNet8_129
import TenNet8_130
import TenNet8_131
import TenNet8_132
import TenNet8_133
import TenNet8_134
import TenNet8_135
import TenNet8_136
import TenNet8_137
import TenNet8_138
import TenNet8_139
import TenNet8_140
import TenNet8_141
import TenNet8_142
import TenNet8_143
import TenNet8_144
import TenNet8_145
import TenNet8_146
import TenNet8_147
import TenNet8_148
import TenNet8_149
import TenNet8_150
import TenNet8_151
import TenNet8_152
import TenNet8_153
import TenNet8_154
import TenNet8_155
import TenNet8_156
import TenNet8_157
import TenNet8_158
import TenNet8_159

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_4 : List (List (List Nat)) := [pack8_128,pack8_129,pack8_130,pack8_131,pack8_132,pack8_133,pack8_134,pack8_135,pack8_136,pack8_137,pack8_138,pack8_139,pack8_140,pack8_141,pack8_142,pack8_143,pack8_144,pack8_145,pack8_146,pack8_147,pack8_148,pack8_149,pack8_150,pack8_151,pack8_152,pack8_153,pack8_154,pack8_155,pack8_156,pack8_157,pack8_158,pack8_159]

theorem net8_4 : ∀ w ∈ cluster8_4.flatten, Impossible w :=
    (netCons (netChecked asked8_128 verified8_128)
    (netCons (netChecked asked8_129 verified8_129)
    (netCons (netChecked asked8_130 verified8_130)
    (netCons (netChecked asked8_131 verified8_131)
    (netCons (netChecked asked8_132 verified8_132)
    (netCons (netChecked asked8_133 verified8_133)
    (netCons (netChecked asked8_134 verified8_134)
    (netCons (netChecked asked8_135 verified8_135)
    (netCons (netChecked asked8_136 verified8_136)
    (netCons (netChecked asked8_137 verified8_137)
    (netCons (netChecked asked8_138 verified8_138)
    (netCons (netChecked asked8_139 verified8_139)
    (netCons (netChecked asked8_140 verified8_140)
    (netCons (netChecked asked8_141 verified8_141)
    (netCons (netChecked asked8_142 verified8_142)
    (netCons (netChecked asked8_143 verified8_143)
    (netCons (netChecked asked8_144 verified8_144)
    (netCons (netChecked asked8_145 verified8_145)
    (netCons (netChecked asked8_146 verified8_146)
    (netCons (netChecked asked8_147 verified8_147)
    (netCons (netChecked asked8_148 verified8_148)
    (netCons (netChecked asked8_149 verified8_149)
    (netCons (netChecked asked8_150 verified8_150)
    (netCons (netChecked asked8_151 verified8_151)
    (netCons (netChecked asked8_152 verified8_152)
    (netCons (netChecked asked8_153 verified8_153)
    (netCons (netChecked asked8_154 verified8_154)
    (netCons (netChecked asked8_155 verified8_155)
    (netCons (netChecked asked8_156 verified8_156)
    (netCons (netChecked asked8_157 verified8_157)
    (netCons (netChecked asked8_158 verified8_158)
    (netCons (netChecked asked8_159 verified8_159)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

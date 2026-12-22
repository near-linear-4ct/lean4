import TenBalance
import TenNet8_160
import NineAskedPack8_5
import TenNet8_161
import TenNet8_162
import TenNet8_163
import TenNet8_164
import TenNet8_165
import TenNet8_166
import TenNet8_167
import TenNet8_168
import TenNet8_169
import TenNet8_170
import TenNet8_171
import TenNet8_172
import TenNet8_173
import TenNet8_174
import TenNet8_175
import TenNet8_176
import TenNet8_177
import TenNet8_178
import TenNet8_179
import TenNet8_180
import TenNet8_181
import TenNet8_182
import TenNet8_183
import TenNet8_184
import TenNet8_185
import TenNet8_186
import TenNet8_187
import TenNet8_188
import TenNet8_189
import TenNet8_190
import TenNet8_191

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_5 : List (List (List Nat)) := [pack8_160,pack8_161,pack8_162,pack8_163,pack8_164,pack8_165,pack8_166,pack8_167,pack8_168,pack8_169,pack8_170,pack8_171,pack8_172,pack8_173,pack8_174,pack8_175,pack8_176,pack8_177,pack8_178,pack8_179,pack8_180,pack8_181,pack8_182,pack8_183,pack8_184,pack8_185,pack8_186,pack8_187,pack8_188,pack8_189,pack8_190,pack8_191]

theorem net8_5 : ∀ w ∈ cluster8_5.flatten, Impossible w :=
    (netCons (netChecked asked8_160 verified8_160)
    (netCons (netChecked asked8_161 verified8_161)
    (netCons (netChecked asked8_162 verified8_162)
    (netCons (netChecked asked8_163 verified8_163)
    (netCons (netChecked asked8_164 verified8_164)
    (netCons (netChecked asked8_165 verified8_165)
    (netCons (netChecked asked8_166 verified8_166)
    (netCons (netChecked asked8_167 verified8_167)
    (netCons (netChecked asked8_168 verified8_168)
    (netCons (netChecked asked8_169 verified8_169)
    (netCons (netChecked asked8_170 verified8_170)
    (netCons (netChecked asked8_171 verified8_171)
    (netCons (netChecked asked8_172 verified8_172)
    (netCons (netChecked asked8_173 verified8_173)
    (netCons (netChecked asked8_174 verified8_174)
    (netCons (netChecked asked8_175 verified8_175)
    (netCons (netChecked asked8_176 verified8_176)
    (netCons (netChecked asked8_177 verified8_177)
    (netCons (netChecked asked8_178 verified8_178)
    (netCons (netChecked asked8_179 verified8_179)
    (netCons (netChecked asked8_180 verified8_180)
    (netCons (netChecked asked8_181 verified8_181)
    (netCons (netChecked asked8_182 verified8_182)
    (netCons (netChecked asked8_183 verified8_183)
    (netCons (netChecked asked8_184 verified8_184)
    (netCons (netChecked asked8_185 verified8_185)
    (netCons (netChecked asked8_186 verified8_186)
    (netCons (netChecked asked8_187 verified8_187)
    (netCons (netChecked asked8_188 verified8_188)
    (netCons (netChecked asked8_189 verified8_189)
    (netCons (netChecked asked8_190 verified8_190)
    (netCons (netChecked asked8_191 verified8_191)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

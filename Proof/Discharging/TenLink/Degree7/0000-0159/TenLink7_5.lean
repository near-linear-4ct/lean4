import TenBalance
import TenNet7_160
import NineAskedPack7_5
import TenNet7_161
import TenNet7_162
import TenNet7_163
import TenNet7_164
import TenNet7_165
import TenNet7_166
import TenNet7_167
import TenNet7_168
import TenNet7_169
import TenNet7_170
import TenNet7_171
import TenNet7_172
import TenNet7_173
import TenNet7_174
import TenNet7_175
import TenNet7_176
import TenNet7_177
import TenNet7_178
import TenNet7_179
import TenNet7_180
import TenNet7_181
import TenNet7_182
import TenNet7_183
import TenNet7_184
import TenNet7_185
import TenNet7_186
import TenNet7_187
import TenNet7_188
import TenNet7_189
import TenNet7_190
import TenNet7_191

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster7_5 : List (List (List Nat)) := [pack7_160,pack7_161,pack7_162,pack7_163,pack7_164,pack7_165,pack7_166,pack7_167,pack7_168,pack7_169,pack7_170,pack7_171,pack7_172,pack7_173,pack7_174,pack7_175,pack7_176,pack7_177,pack7_178,pack7_179,pack7_180,pack7_181,pack7_182,pack7_183,pack7_184,pack7_185,pack7_186,pack7_187,pack7_188,pack7_189,pack7_190,pack7_191]

theorem net7_5 : ∀ w ∈ cluster7_5.flatten, Impossible w :=
    (netCons (netChecked asked7_160 verified7_160)
    (netCons (netChecked asked7_161 verified7_161)
    (netCons (netChecked asked7_162 verified7_162)
    (netCons (netChecked asked7_163 verified7_163)
    (netCons (netChecked asked7_164 verified7_164)
    (netCons (netChecked asked7_165 verified7_165)
    (netCons (netChecked asked7_166 verified7_166)
    (netCons (netChecked asked7_167 verified7_167)
    (netCons (netChecked asked7_168 verified7_168)
    (netCons (netChecked asked7_169 verified7_169)
    (netCons (netChecked asked7_170 verified7_170)
    (netCons (netChecked asked7_171 verified7_171)
    (netCons (netChecked asked7_172 verified7_172)
    (netCons (netChecked asked7_173 verified7_173)
    (netCons (netChecked asked7_174 verified7_174)
    (netCons (netChecked asked7_175 verified7_175)
    (netCons (netChecked asked7_176 verified7_176)
    (netCons (netChecked asked7_177 verified7_177)
    (netCons (netChecked asked7_178 verified7_178)
    (netCons (netChecked asked7_179 verified7_179)
    (netCons (netChecked asked7_180 verified7_180)
    (netCons (netChecked asked7_181 verified7_181)
    (netCons (netChecked asked7_182 verified7_182)
    (netCons (netChecked asked7_183 verified7_183)
    (netCons (netChecked asked7_184 verified7_184)
    (netCons (netChecked asked7_185 verified7_185)
    (netCons (netChecked asked7_186 verified7_186)
    (netCons (netChecked asked7_187 verified7_187)
    (netCons (netChecked asked7_188 verified7_188)
    (netCons (netChecked asked7_189 verified7_189)
    (netCons (netChecked asked7_190 verified7_190)
    (netCons (netChecked asked7_191 verified7_191)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

import TenBalance
import TenNet8_192
import NineAskedPack8_6
import TenNet8_193
import TenNet8_194
import TenNet8_195
import TenNet8_196
import TenNet8_197
import TenNet8_198
import TenNet8_199
import TenNet8_200
import TenNet8_201
import TenNet8_202
import TenNet8_203
import TenNet8_204
import TenNet8_205
import TenNet8_206
import TenNet8_207
import TenNet8_208
import TenNet8_209
import TenNet8_210
import TenNet8_211
import TenNet8_212
import TenNet8_213
import TenNet8_214
import TenNet8_215
import TenNet8_216
import TenNet8_217
import TenNet8_218
import TenNet8_219
import TenNet8_220
import TenNet8_221
import TenNet8_222
import TenNet8_223

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_6 : List (List (List Nat)) := [pack8_192,pack8_193,pack8_194,pack8_195,pack8_196,pack8_197,pack8_198,pack8_199,pack8_200,pack8_201,pack8_202,pack8_203,pack8_204,pack8_205,pack8_206,pack8_207,pack8_208,pack8_209,pack8_210,pack8_211,pack8_212,pack8_213,pack8_214,pack8_215,pack8_216,pack8_217,pack8_218,pack8_219,pack8_220,pack8_221,pack8_222,pack8_223]

theorem net8_6 : ∀ w ∈ cluster8_6.flatten, Impossible w :=
    (netCons (netChecked asked8_192 verified8_192)
    (netCons (netChecked asked8_193 verified8_193)
    (netCons (netChecked asked8_194 verified8_194)
    (netCons (netChecked asked8_195 verified8_195)
    (netCons (netChecked asked8_196 verified8_196)
    (netCons (netChecked asked8_197 verified8_197)
    (netCons (netChecked asked8_198 verified8_198)
    (netCons (netChecked asked8_199 verified8_199)
    (netCons (netChecked asked8_200 verified8_200)
    (netCons (netChecked asked8_201 verified8_201)
    (netCons (netChecked asked8_202 verified8_202)
    (netCons (netChecked asked8_203 verified8_203)
    (netCons (netChecked asked8_204 verified8_204)
    (netCons (netChecked asked8_205 verified8_205)
    (netCons (netChecked asked8_206 verified8_206)
    (netCons (netChecked asked8_207 verified8_207)
    (netCons (netChecked asked8_208 verified8_208)
    (netCons (netChecked asked8_209 verified8_209)
    (netCons (netChecked asked8_210 verified8_210)
    (netCons (netChecked asked8_211 verified8_211)
    (netCons (netChecked asked8_212 verified8_212)
    (netCons (netChecked asked8_213 verified8_213)
    (netCons (netChecked asked8_214 verified8_214)
    (netCons (netChecked asked8_215 verified8_215)
    (netCons (netChecked asked8_216 verified8_216)
    (netCons (netChecked asked8_217 verified8_217)
    (netCons (netChecked asked8_218 verified8_218)
    (netCons (netChecked asked8_219 verified8_219)
    (netCons (netChecked asked8_220 verified8_220)
    (netCons (netChecked asked8_221 verified8_221)
    (netCons (netChecked asked8_222 verified8_222)
    (netCons (netChecked asked8_223 verified8_223)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

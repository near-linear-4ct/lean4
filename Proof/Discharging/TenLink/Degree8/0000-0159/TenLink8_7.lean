import TenBalance
import TenNet8_224
import NineAskedPack8_7
import TenNet8_225
import TenNet8_226
import TenNet8_227
import TenNet8_228
import TenNet8_229
import TenNet8_230
import TenNet8_231
import TenNet8_232
import TenNet8_233
import TenNet8_234
import TenNet8_235
import TenNet8_236
import TenNet8_237
import TenNet8_238
import TenNet8_239
import TenNet8_240
import TenNet8_241
import TenNet8_242
import TenNet8_243
import TenNet8_244
import TenNet8_245
import TenNet8_246
import TenNet8_247
import TenNet8_248
import TenNet8_249
import TenNet8_250
import TenNet8_251
import TenNet8_252
import TenNet8_253
import TenNet8_254
import TenNet8_255

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_7 : List (List (List Nat)) := [pack8_224,pack8_225,pack8_226,pack8_227,pack8_228,pack8_229,pack8_230,pack8_231,pack8_232,pack8_233,pack8_234,pack8_235,pack8_236,pack8_237,pack8_238,pack8_239,pack8_240,pack8_241,pack8_242,pack8_243,pack8_244,pack8_245,pack8_246,pack8_247,pack8_248,pack8_249,pack8_250,pack8_251,pack8_252,pack8_253,pack8_254,pack8_255]

theorem net8_7 : ∀ w ∈ cluster8_7.flatten, Impossible w :=
    (netCons (netChecked asked8_224 verified8_224)
    (netCons (netChecked asked8_225 verified8_225)
    (netCons (netChecked asked8_226 verified8_226)
    (netCons (netChecked asked8_227 verified8_227)
    (netCons (netChecked asked8_228 verified8_228)
    (netCons (netChecked asked8_229 verified8_229)
    (netCons (netChecked asked8_230 verified8_230)
    (netCons (netChecked asked8_231 verified8_231)
    (netCons (netChecked asked8_232 verified8_232)
    (netCons (netChecked asked8_233 verified8_233)
    (netCons (netChecked asked8_234 verified8_234)
    (netCons (netChecked asked8_235 verified8_235)
    (netCons (netChecked asked8_236 verified8_236)
    (netCons (netChecked asked8_237 verified8_237)
    (netCons (netChecked asked8_238 verified8_238)
    (netCons (netChecked asked8_239 verified8_239)
    (netCons (netChecked asked8_240 verified8_240)
    (netCons (netChecked asked8_241 verified8_241)
    (netCons (netChecked asked8_242 verified8_242)
    (netCons (netChecked asked8_243 verified8_243)
    (netCons (netChecked asked8_244 verified8_244)
    (netCons (netChecked asked8_245 verified8_245)
    (netCons (netChecked asked8_246 verified8_246)
    (netCons (netChecked asked8_247 verified8_247)
    (netCons (netChecked asked8_248 verified8_248)
    (netCons (netChecked asked8_249 verified8_249)
    (netCons (netChecked asked8_250 verified8_250)
    (netCons (netChecked asked8_251 verified8_251)
    (netCons (netChecked asked8_252 verified8_252)
    (netCons (netChecked asked8_253 verified8_253)
    (netCons (netChecked asked8_254 verified8_254)
    (netCons (netChecked asked8_255 verified8_255)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

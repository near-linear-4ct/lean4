import TenBalance
import TenNet8_256
import NineAskedPack8_8
import TenNet8_257
import TenNet8_258
import TenNet8_259
import TenNet8_260
import TenNet8_261
import TenNet8_262
import TenNet8_263
import TenNet8_264
import TenNet8_265
import TenNet8_266
import TenNet8_267
import TenNet8_268
import TenNet8_269
import TenNet8_270
import TenNet8_271
import TenNet8_272
import TenNet8_273
import TenNet8_274
import TenNet8_275
import TenNet8_276
import TenNet8_277
import TenNet8_278
import TenNet8_279
import TenNet8_280
import TenNet8_281
import TenNet8_282
import TenNet8_283
import TenNet8_284
import TenNet8_285
import TenNet8_286
import TenNet8_287

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_8 : List (List (List Nat)) := [pack8_256,pack8_257,pack8_258,pack8_259,pack8_260,pack8_261,pack8_262,pack8_263,pack8_264,pack8_265,pack8_266,pack8_267,pack8_268,pack8_269,pack8_270,pack8_271,pack8_272,pack8_273,pack8_274,pack8_275,pack8_276,pack8_277,pack8_278,pack8_279,pack8_280,pack8_281,pack8_282,pack8_283,pack8_284,pack8_285,pack8_286,pack8_287]

theorem net8_8 : ∀ w ∈ cluster8_8.flatten, Impossible w :=
    (netCons (netChecked asked8_256 verified8_256)
    (netCons (netChecked asked8_257 verified8_257)
    (netCons (netChecked asked8_258 verified8_258)
    (netCons (netChecked asked8_259 verified8_259)
    (netCons (netChecked asked8_260 verified8_260)
    (netCons (netChecked asked8_261 verified8_261)
    (netCons (netChecked asked8_262 verified8_262)
    (netCons (netChecked asked8_263 verified8_263)
    (netCons (netChecked asked8_264 verified8_264)
    (netCons (netChecked asked8_265 verified8_265)
    (netCons (netChecked asked8_266 verified8_266)
    (netCons (netChecked asked8_267 verified8_267)
    (netCons (netChecked asked8_268 verified8_268)
    (netCons (netChecked asked8_269 verified8_269)
    (netCons (netChecked asked8_270 verified8_270)
    (netCons (netChecked asked8_271 verified8_271)
    (netCons (netChecked asked8_272 verified8_272)
    (netCons (netChecked asked8_273 verified8_273)
    (netCons (netChecked asked8_274 verified8_274)
    (netCons (netChecked asked8_275 verified8_275)
    (netCons (netChecked asked8_276 verified8_276)
    (netCons (netChecked asked8_277 verified8_277)
    (netCons (netChecked asked8_278 verified8_278)
    (netCons (netChecked asked8_279 verified8_279)
    (netCons (netChecked asked8_280 verified8_280)
    (netCons (netChecked asked8_281 verified8_281)
    (netCons (netChecked asked8_282 verified8_282)
    (netCons (netChecked asked8_283 verified8_283)
    (netCons (netChecked asked8_284 verified8_284)
    (netCons (netChecked asked8_285 verified8_285)
    (netCons (netChecked asked8_286 verified8_286)
    (netCons (netChecked asked8_287 verified8_287)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

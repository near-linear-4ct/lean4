import TenBalance
import TenNet8_288
import NineAskedPack8_9
import TenNet8_289
import TenNet8_290
import TenNet8_291
import TenNet8_292
import TenNet8_293
import TenNet8_294
import TenNet8_295
import TenNet8_296
import TenNet8_297
import TenNet8_298
import TenNet8_299
import TenNet8_300
import TenNet8_301
import TenNet8_302
import TenNet8_303
import TenNet8_304
import TenNet8_305
import TenNet8_306
import TenNet8_307
import TenNet8_308
import TenNet8_309
import TenNet8_310
import TenNet8_311
import TenNet8_312
import TenNet8_313
import TenNet8_314
import TenNet8_315
import TenNet8_316
import TenNet8_317
import TenNet8_318
import TenNet8_319

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_9 : List (List (List Nat)) := [pack8_288,pack8_289,pack8_290,pack8_291,pack8_292,pack8_293,pack8_294,pack8_295,pack8_296,pack8_297,pack8_298,pack8_299,pack8_300,pack8_301,pack8_302,pack8_303,pack8_304,pack8_305,pack8_306,pack8_307,pack8_308,pack8_309,pack8_310,pack8_311,pack8_312,pack8_313,pack8_314,pack8_315,pack8_316,pack8_317,pack8_318,pack8_319]

theorem net8_9 : ∀ w ∈ cluster8_9.flatten, Impossible w :=
    (netCons (netChecked asked8_288 verified8_288)
    (netCons (netChecked asked8_289 verified8_289)
    (netCons (netChecked asked8_290 verified8_290)
    (netCons (netChecked asked8_291 verified8_291)
    (netCons (netChecked asked8_292 verified8_292)
    (netCons (netChecked asked8_293 verified8_293)
    (netCons (netChecked asked8_294 verified8_294)
    (netCons (netChecked asked8_295 verified8_295)
    (netCons (netChecked asked8_296 verified8_296)
    (netCons (netChecked asked8_297 verified8_297)
    (netCons (netChecked asked8_298 verified8_298)
    (netCons (netChecked asked8_299 verified8_299)
    (netCons (netChecked asked8_300 verified8_300)
    (netCons (netChecked asked8_301 verified8_301)
    (netCons (netChecked asked8_302 verified8_302)
    (netCons (netChecked asked8_303 verified8_303)
    (netCons (netChecked asked8_304 verified8_304)
    (netCons (netChecked asked8_305 verified8_305)
    (netCons (netChecked asked8_306 verified8_306)
    (netCons (netChecked asked8_307 verified8_307)
    (netCons (netChecked asked8_308 verified8_308)
    (netCons (netChecked asked8_309 verified8_309)
    (netCons (netChecked asked8_310 verified8_310)
    (netCons (netChecked asked8_311 verified8_311)
    (netCons (netChecked asked8_312 verified8_312)
    (netCons (netChecked asked8_313 verified8_313)
    (netCons (netChecked asked8_314 verified8_314)
    (netCons (netChecked asked8_315 verified8_315)
    (netCons (netChecked asked8_316 verified8_316)
    (netCons (netChecked asked8_317 verified8_317)
    (netCons (netChecked asked8_318 verified8_318)
    (netCons (netChecked asked8_319 verified8_319)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

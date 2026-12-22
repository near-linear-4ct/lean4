import TenBalance
import TenNet8_320
import NineAskedPack8_10
import TenNet8_321
import TenNet8_322
import TenNet8_323
import TenNet8_324
import TenNet8_325
import TenNet8_326
import TenNet8_327
import TenNet8_328
import TenNet8_329
import TenNet8_330
import TenNet8_331
import TenNet8_332
import TenNet8_333
import TenNet8_334
import TenNet8_335
import TenNet8_336
import TenNet8_337
import TenNet8_338
import TenNet8_339
import TenNet8_340
import TenNet8_341
import TenNet8_342
import TenNet8_343
import TenNet8_344
import TenNet8_345
import TenNet8_346
import TenNet8_347
import TenNet8_348
import TenNet8_349
import TenNet8_350
import TenNet8_351

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_10 : List (List (List Nat)) := [pack8_320,pack8_321,pack8_322,pack8_323,pack8_324,pack8_325,pack8_326,pack8_327,pack8_328,pack8_329,pack8_330,pack8_331,pack8_332,pack8_333,pack8_334,pack8_335,pack8_336,pack8_337,pack8_338,pack8_339,pack8_340,pack8_341,pack8_342,pack8_343,pack8_344,pack8_345,pack8_346,pack8_347,pack8_348,pack8_349,pack8_350,pack8_351]

theorem net8_10 : ∀ w ∈ cluster8_10.flatten, Impossible w :=
    (netCons (netChecked asked8_320 verified8_320)
    (netCons (netChecked asked8_321 verified8_321)
    (netCons (netChecked asked8_322 verified8_322)
    (netCons (netChecked asked8_323 verified8_323)
    (netCons (netChecked asked8_324 verified8_324)
    (netCons (netChecked asked8_325 verified8_325)
    (netCons (netChecked asked8_326 verified8_326)
    (netCons (netChecked asked8_327 verified8_327)
    (netCons (netChecked asked8_328 verified8_328)
    (netCons (netChecked asked8_329 verified8_329)
    (netCons (netChecked asked8_330 verified8_330)
    (netCons (netChecked asked8_331 verified8_331)
    (netCons (netChecked asked8_332 verified8_332)
    (netCons (netChecked asked8_333 verified8_333)
    (netCons (netChecked asked8_334 verified8_334)
    (netCons (netChecked asked8_335 verified8_335)
    (netCons (netChecked asked8_336 verified8_336)
    (netCons (netChecked asked8_337 verified8_337)
    (netCons (netChecked asked8_338 verified8_338)
    (netCons (netChecked asked8_339 verified8_339)
    (netCons (netChecked asked8_340 verified8_340)
    (netCons (netChecked asked8_341 verified8_341)
    (netCons (netChecked asked8_342 verified8_342)
    (netCons (netChecked asked8_343 verified8_343)
    (netCons (netChecked asked8_344 verified8_344)
    (netCons (netChecked asked8_345 verified8_345)
    (netCons (netChecked asked8_346 verified8_346)
    (netCons (netChecked asked8_347 verified8_347)
    (netCons (netChecked asked8_348 verified8_348)
    (netCons (netChecked asked8_349 verified8_349)
    (netCons (netChecked asked8_350 verified8_350)
    (netCons (netChecked asked8_351 verified8_351)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

import TenBalance
import TenNet7_320
import NineAskedPack7_10
import TenNet7_321
import TenNet7_322
import TenNet7_323
import TenNet7_324
import TenNet7_325
import TenNet7_326
import TenNet7_327
import TenNet7_328
import TenNet7_329
import TenNet7_330
import TenNet7_331
import TenNet7_332
import TenNet7_333
import TenNet7_334
import TenNet7_335
import TenNet7_336
import TenNet7_337
import TenNet7_338
import TenNet7_339
import TenNet7_340
import TenNet7_341
import TenNet7_342
import TenNet7_343
import TenNet7_344
import TenNet7_345
import TenNet7_346
import TenNet7_347
import TenNet7_348

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster7_10 : List (List (List Nat)) := [pack7_320,pack7_321,pack7_322,pack7_323,pack7_324,pack7_325,pack7_326,pack7_327,pack7_328,pack7_329,pack7_330,pack7_331,pack7_332,pack7_333,pack7_334,pack7_335,pack7_336,pack7_337,pack7_338,pack7_339,pack7_340,pack7_341,pack7_342,pack7_343,pack7_344,pack7_345,pack7_346,pack7_347,pack7_348]

theorem net7_10 : ∀ w ∈ cluster7_10.flatten, Impossible w :=
    (netCons (netChecked asked7_320 verified7_320)
    (netCons (netChecked asked7_321 verified7_321)
    (netCons (netChecked asked7_322 verified7_322)
    (netCons (netChecked asked7_323 verified7_323)
    (netCons (netChecked asked7_324 verified7_324)
    (netCons (netChecked asked7_325 verified7_325)
    (netCons (netChecked asked7_326 verified7_326)
    (netCons (netChecked asked7_327 verified7_327)
    (netCons (netChecked asked7_328 verified7_328)
    (netCons (netChecked asked7_329 verified7_329)
    (netCons (netChecked asked7_330 verified7_330)
    (netCons (netChecked asked7_331 verified7_331)
    (netCons (netChecked asked7_332 verified7_332)
    (netCons (netChecked asked7_333 verified7_333)
    (netCons (netChecked asked7_334 verified7_334)
    (netCons (netChecked asked7_335 verified7_335)
    (netCons (netChecked asked7_336 verified7_336)
    (netCons (netChecked asked7_337 verified7_337)
    (netCons (netChecked asked7_338 verified7_338)
    (netCons (netChecked asked7_339 verified7_339)
    (netCons (netChecked asked7_340 verified7_340)
    (netCons (netChecked asked7_341 verified7_341)
    (netCons (netChecked asked7_342 verified7_342)
    (netCons (netChecked asked7_343 verified7_343)
    (netCons (netChecked asked7_344 verified7_344)
    (netCons (netChecked asked7_345 verified7_345)
    (netCons (netChecked asked7_346 verified7_346)
    (netCons (netChecked asked7_347 verified7_347)
    (netCons (netChecked asked7_348 verified7_348)
    netNil)))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

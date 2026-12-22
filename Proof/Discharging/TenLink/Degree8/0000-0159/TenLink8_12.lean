import TenBalance
import TenNet8_384
import NineAskedPack8_12
import TenNet8_385
import TenNet8_386
import TenNet8_387
import TenNet8_388
import TenNet8_389
import TenNet8_390
import TenNet8_391
import TenNet8_392
import TenNet8_393
import TenNet8_394
import TenNet8_395
import TenNet8_396
import TenNet8_397
import TenNet8_398
import TenNet8_399
import TenNet8_400
import TenNet8_401
import TenNet8_402
import TenNet8_403
import TenNet8_404
import TenNet8_405
import TenNet8_406
import TenNet8_407
import TenNet8_408
import TenNet8_409
import TenNet8_410
import TenNet8_411
import TenNet8_412
import TenNet8_413
import TenNet8_414
import TenNet8_415

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_12 : List (List (List Nat)) := [pack8_384,pack8_385,pack8_386,pack8_387,pack8_388,pack8_389,pack8_390,pack8_391,pack8_392,pack8_393,pack8_394,pack8_395,pack8_396,pack8_397,pack8_398,pack8_399,pack8_400,pack8_401,pack8_402,pack8_403,pack8_404,pack8_405,pack8_406,pack8_407,pack8_408,pack8_409,pack8_410,pack8_411,pack8_412,pack8_413,pack8_414,pack8_415]

theorem net8_12 : ∀ w ∈ cluster8_12.flatten, Impossible w :=
    (netCons (netChecked asked8_384 verified8_384)
    (netCons (netChecked asked8_385 verified8_385)
    (netCons (netChecked asked8_386 verified8_386)
    (netCons (netChecked asked8_387 verified8_387)
    (netCons (netChecked asked8_388 verified8_388)
    (netCons (netChecked asked8_389 verified8_389)
    (netCons (netChecked asked8_390 verified8_390)
    (netCons (netChecked asked8_391 verified8_391)
    (netCons (netChecked asked8_392 verified8_392)
    (netCons (netChecked asked8_393 verified8_393)
    (netCons (netChecked asked8_394 verified8_394)
    (netCons (netChecked asked8_395 verified8_395)
    (netCons (netChecked asked8_396 verified8_396)
    (netCons (netChecked asked8_397 verified8_397)
    (netCons (netChecked asked8_398 verified8_398)
    (netCons (netChecked asked8_399 verified8_399)
    (netCons (netChecked asked8_400 verified8_400)
    (netCons (netChecked asked8_401 verified8_401)
    (netCons (netChecked asked8_402 verified8_402)
    (netCons (netChecked asked8_403 verified8_403)
    (netCons (netChecked asked8_404 verified8_404)
    (netCons (netChecked asked8_405 verified8_405)
    (netCons (netChecked asked8_406 verified8_406)
    (netCons (netChecked asked8_407 verified8_407)
    (netCons (netChecked asked8_408 verified8_408)
    (netCons (netChecked asked8_409 verified8_409)
    (netCons (netChecked asked8_410 verified8_410)
    (netCons (netChecked asked8_411 verified8_411)
    (netCons (netChecked asked8_412 verified8_412)
    (netCons (netChecked asked8_413 verified8_413)
    (netCons (netChecked asked8_414 verified8_414)
    (netCons (netChecked asked8_415 verified8_415)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

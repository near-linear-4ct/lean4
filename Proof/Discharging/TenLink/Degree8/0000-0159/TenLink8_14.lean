import TenBalance
import TenNet8_448
import NineAskedPack8_14
import TenNet8_449
import TenNet8_450
import TenNet8_451
import TenNet8_452
import TenNet8_453
import TenNet8_454
import TenNet8_455
import TenNet8_456
import TenNet8_457
import TenNet8_458
import TenNet8_459
import TenNet8_460
import TenNet8_461
import TenNet8_462
import TenNet8_463
import TenNet8_464
import TenNet8_465
import TenNet8_466
import TenNet8_467
import TenNet8_468
import TenNet8_469
import TenNet8_470
import TenNet8_471
import TenNet8_472
import TenNet8_473
import TenNet8_474
import TenNet8_475
import TenNet8_476
import TenNet8_477
import TenNet8_478
import TenNet8_479

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_14 : List (List (List Nat)) := [pack8_448,pack8_449,pack8_450,pack8_451,pack8_452,pack8_453,pack8_454,pack8_455,pack8_456,pack8_457,pack8_458,pack8_459,pack8_460,pack8_461,pack8_462,pack8_463,pack8_464,pack8_465,pack8_466,pack8_467,pack8_468,pack8_469,pack8_470,pack8_471,pack8_472,pack8_473,pack8_474,pack8_475,pack8_476,pack8_477,pack8_478,pack8_479]

theorem net8_14 : ∀ w ∈ cluster8_14.flatten, Impossible w :=
    (netCons (netChecked asked8_448 verified8_448)
    (netCons (netChecked asked8_449 verified8_449)
    (netCons (netChecked asked8_450 verified8_450)
    (netCons (netChecked asked8_451 verified8_451)
    (netCons (netChecked asked8_452 verified8_452)
    (netCons (netChecked asked8_453 verified8_453)
    (netCons (netChecked asked8_454 verified8_454)
    (netCons (netChecked asked8_455 verified8_455)
    (netCons (netChecked asked8_456 verified8_456)
    (netCons (netChecked asked8_457 verified8_457)
    (netCons (netChecked asked8_458 verified8_458)
    (netCons (netChecked asked8_459 verified8_459)
    (netCons (netChecked asked8_460 verified8_460)
    (netCons (netChecked asked8_461 verified8_461)
    (netCons (netChecked asked8_462 verified8_462)
    (netCons (netChecked asked8_463 verified8_463)
    (netCons (netChecked asked8_464 verified8_464)
    (netCons (netChecked asked8_465 verified8_465)
    (netCons (netChecked asked8_466 verified8_466)
    (netCons (netChecked asked8_467 verified8_467)
    (netCons (netChecked asked8_468 verified8_468)
    (netCons (netChecked asked8_469 verified8_469)
    (netCons (netChecked asked8_470 verified8_470)
    (netCons (netChecked asked8_471 verified8_471)
    (netCons (netChecked asked8_472 verified8_472)
    (netCons (netChecked asked8_473 verified8_473)
    (netCons (netChecked asked8_474 verified8_474)
    (netCons (netChecked asked8_475 verified8_475)
    (netCons (netChecked asked8_476 verified8_476)
    (netCons (netChecked asked8_477 verified8_477)
    (netCons (netChecked asked8_478 verified8_478)
    (netCons (netChecked asked8_479 verified8_479)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

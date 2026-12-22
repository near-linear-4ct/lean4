import TenBalance
import TenNet8_480
import NineAskedPack8_15
import TenNet8_481
import TenNet8_482
import TenNet8_483
import TenNet8_484
import TenNet8_485
import TenNet8_486
import TenNet8_487
import TenNet8_488
import TenNet8_489
import TenNet8_490
import TenNet8_491
import TenNet8_492
import TenNet8_493
import TenNet8_494
import TenNet8_495
import TenNet8_496
import TenNet8_497
import TenNet8_498
import TenNet8_499
import TenNet8_500
import TenNet8_501
import TenNet8_502
import TenNet8_503
import TenNet8_504
import TenNet8_505
import TenNet8_506
import TenNet8_507
import TenNet8_508
import TenNet8_509
import TenNet8_510
import TenNet8_511

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_15 : List (List (List Nat)) := [pack8_480,pack8_481,pack8_482,pack8_483,pack8_484,pack8_485,pack8_486,pack8_487,pack8_488,pack8_489,pack8_490,pack8_491,pack8_492,pack8_493,pack8_494,pack8_495,pack8_496,pack8_497,pack8_498,pack8_499,pack8_500,pack8_501,pack8_502,pack8_503,pack8_504,pack8_505,pack8_506,pack8_507,pack8_508,pack8_509,pack8_510,pack8_511]

theorem net8_15 : ∀ w ∈ cluster8_15.flatten, Impossible w :=
    (netCons (netChecked asked8_480 verified8_480)
    (netCons (netChecked asked8_481 verified8_481)
    (netCons (netChecked asked8_482 verified8_482)
    (netCons (netChecked asked8_483 verified8_483)
    (netCons (netChecked asked8_484 verified8_484)
    (netCons (netChecked asked8_485 verified8_485)
    (netCons (netChecked asked8_486 verified8_486)
    (netCons (netChecked asked8_487 verified8_487)
    (netCons (netChecked asked8_488 verified8_488)
    (netCons (netChecked asked8_489 verified8_489)
    (netCons (netChecked asked8_490 verified8_490)
    (netCons (netChecked asked8_491 verified8_491)
    (netCons (netChecked asked8_492 verified8_492)
    (netCons (netChecked asked8_493 verified8_493)
    (netCons (netChecked asked8_494 verified8_494)
    (netCons (netChecked asked8_495 verified8_495)
    (netCons (netChecked asked8_496 verified8_496)
    (netCons (netChecked asked8_497 verified8_497)
    (netCons (netChecked asked8_498 verified8_498)
    (netCons (netChecked asked8_499 verified8_499)
    (netCons (netChecked asked8_500 verified8_500)
    (netCons (netChecked asked8_501 verified8_501)
    (netCons (netChecked asked8_502 verified8_502)
    (netCons (netChecked asked8_503 verified8_503)
    (netCons (netChecked asked8_504 verified8_504)
    (netCons (netChecked asked8_505 verified8_505)
    (netCons (netChecked asked8_506 verified8_506)
    (netCons (netChecked asked8_507 verified8_507)
    (netCons (netChecked asked8_508 verified8_508)
    (netCons (netChecked asked8_509 verified8_509)
    (netCons (netChecked asked8_510 verified8_510)
    (netCons (netChecked asked8_511 verified8_511)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

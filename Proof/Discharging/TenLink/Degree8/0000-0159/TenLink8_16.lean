import TenBalance
import TenNet8_512
import NineAskedPack8_16
import TenNet8_513
import TenNet8_514
import TenNet8_515
import TenNet8_516
import TenNet8_517
import TenNet8_518
import TenNet8_519
import TenNet8_520
import TenNet8_521
import TenNet8_522
import TenNet8_523
import TenNet8_524
import TenNet8_525
import TenNet8_526
import TenNet8_527
import TenNet8_528
import TenNet8_529
import TenNet8_530
import TenNet8_531
import TenNet8_532
import TenNet8_533
import TenNet8_534
import TenNet8_535
import TenNet8_536
import TenNet8_537
import TenNet8_538
import TenNet8_539
import TenNet8_540
import TenNet8_541
import TenNet8_542
import TenNet8_543

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_16 : List (List (List Nat)) := [pack8_512,pack8_513,pack8_514,pack8_515,pack8_516,pack8_517,pack8_518,pack8_519,pack8_520,pack8_521,pack8_522,pack8_523,pack8_524,pack8_525,pack8_526,pack8_527,pack8_528,pack8_529,pack8_530,pack8_531,pack8_532,pack8_533,pack8_534,pack8_535,pack8_536,pack8_537,pack8_538,pack8_539,pack8_540,pack8_541,pack8_542,pack8_543]

theorem net8_16 : ∀ w ∈ cluster8_16.flatten, Impossible w :=
    (netCons (netChecked asked8_512 verified8_512)
    (netCons (netChecked asked8_513 verified8_513)
    (netCons (netChecked asked8_514 verified8_514)
    (netCons (netChecked asked8_515 verified8_515)
    (netCons (netChecked asked8_516 verified8_516)
    (netCons (netChecked asked8_517 verified8_517)
    (netCons (netChecked asked8_518 verified8_518)
    (netCons (netChecked asked8_519 verified8_519)
    (netCons (netChecked asked8_520 verified8_520)
    (netCons (netChecked asked8_521 verified8_521)
    (netCons (netChecked asked8_522 verified8_522)
    (netCons (netChecked asked8_523 verified8_523)
    (netCons (netChecked asked8_524 verified8_524)
    (netCons (netChecked asked8_525 verified8_525)
    (netCons (netChecked asked8_526 verified8_526)
    (netCons (netChecked asked8_527 verified8_527)
    (netCons (netChecked asked8_528 verified8_528)
    (netCons (netChecked asked8_529 verified8_529)
    (netCons (netChecked asked8_530 verified8_530)
    (netCons (netChecked asked8_531 verified8_531)
    (netCons (netChecked asked8_532 verified8_532)
    (netCons (netChecked asked8_533 verified8_533)
    (netCons (netChecked asked8_534 verified8_534)
    (netCons (netChecked asked8_535 verified8_535)
    (netCons (netChecked asked8_536 verified8_536)
    (netCons (netChecked asked8_537 verified8_537)
    (netCons (netChecked asked8_538 verified8_538)
    (netCons (netChecked asked8_539 verified8_539)
    (netCons (netChecked asked8_540 verified8_540)
    (netCons (netChecked asked8_541 verified8_541)
    (netCons (netChecked asked8_542 verified8_542)
    (netCons (netChecked asked8_543 verified8_543)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

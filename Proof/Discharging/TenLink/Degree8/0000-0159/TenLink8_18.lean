import TenBalance
import TenNet8_576
import NineAskedPack8_18
import TenNet8_577
import TenNet8_578
import TenNet8_579
import TenNet8_580
import TenNet8_581
import TenNet8_582
import TenNet8_583
import TenNet8_584
import TenNet8_585
import TenNet8_586
import TenNet8_587
import TenNet8_588
import TenNet8_589
import TenNet8_590
import TenNet8_591
import TenNet8_592
import TenNet8_593
import TenNet8_594
import TenNet8_595
import TenNet8_596
import TenNet8_597
import TenNet8_598
import TenNet8_599
import TenNet8_600
import TenNet8_601
import TenNet8_602
import TenNet8_603
import TenNet8_604
import TenNet8_605
import TenNet8_606
import TenNet8_607

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_18 : List (List (List Nat)) := [pack8_576,pack8_577,pack8_578,pack8_579,pack8_580,pack8_581,pack8_582,pack8_583,pack8_584,pack8_585,pack8_586,pack8_587,pack8_588,pack8_589,pack8_590,pack8_591,pack8_592,pack8_593,pack8_594,pack8_595,pack8_596,pack8_597,pack8_598,pack8_599,pack8_600,pack8_601,pack8_602,pack8_603,pack8_604,pack8_605,pack8_606,pack8_607]

theorem net8_18 : ∀ w ∈ cluster8_18.flatten, Impossible w :=
    (netCons (netChecked asked8_576 verified8_576)
    (netCons (netChecked asked8_577 verified8_577)
    (netCons (netChecked asked8_578 verified8_578)
    (netCons (netChecked asked8_579 verified8_579)
    (netCons (netChecked asked8_580 verified8_580)
    (netCons (netChecked asked8_581 verified8_581)
    (netCons (netChecked asked8_582 verified8_582)
    (netCons (netChecked asked8_583 verified8_583)
    (netCons (netChecked asked8_584 verified8_584)
    (netCons (netChecked asked8_585 verified8_585)
    (netCons (netChecked asked8_586 verified8_586)
    (netCons (netChecked asked8_587 verified8_587)
    (netCons (netChecked asked8_588 verified8_588)
    (netCons (netChecked asked8_589 verified8_589)
    (netCons (netChecked asked8_590 verified8_590)
    (netCons (netChecked asked8_591 verified8_591)
    (netCons (netChecked asked8_592 verified8_592)
    (netCons (netChecked asked8_593 verified8_593)
    (netCons (netChecked asked8_594 verified8_594)
    (netCons (netChecked asked8_595 verified8_595)
    (netCons (netChecked asked8_596 verified8_596)
    (netCons (netChecked asked8_597 verified8_597)
    (netCons (netChecked asked8_598 verified8_598)
    (netCons (netChecked asked8_599 verified8_599)
    (netCons (netChecked asked8_600 verified8_600)
    (netCons (netChecked asked8_601 verified8_601)
    (netCons (netChecked asked8_602 verified8_602)
    (netCons (netChecked asked8_603 verified8_603)
    (netCons (netChecked asked8_604 verified8_604)
    (netCons (netChecked asked8_605 verified8_605)
    (netCons (netChecked asked8_606 verified8_606)
    (netCons (netChecked asked8_607 verified8_607)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

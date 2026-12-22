import TenBalance
import TenNet8_640
import NineAskedPack8_20
import TenNet8_641
import TenNet8_642
import TenNet8_643
import TenNet8_644
import TenNet8_645
import TenNet8_646
import TenNet8_647
import TenNet8_648
import TenNet8_649
import TenNet8_650
import TenNet8_651
import TenNet8_652
import TenNet8_653
import TenNet8_654
import TenNet8_655
import TenNet8_656
import TenNet8_657
import TenNet8_658
import TenNet8_659
import TenNet8_660
import TenNet8_661
import TenNet8_662
import TenNet8_663
import TenNet8_664
import TenNet8_665
import TenNet8_666
import TenNet8_667
import TenNet8_668
import TenNet8_669
import TenNet8_670
import TenNet8_671

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_20 : List (List (List Nat)) := [pack8_640,pack8_641,pack8_642,pack8_643,pack8_644,pack8_645,pack8_646,pack8_647,pack8_648,pack8_649,pack8_650,pack8_651,pack8_652,pack8_653,pack8_654,pack8_655,pack8_656,pack8_657,pack8_658,pack8_659,pack8_660,pack8_661,pack8_662,pack8_663,pack8_664,pack8_665,pack8_666,pack8_667,pack8_668,pack8_669,pack8_670,pack8_671]

theorem net8_20 : ∀ w ∈ cluster8_20.flatten, Impossible w :=
    (netCons (netChecked asked8_640 verified8_640)
    (netCons (netChecked asked8_641 verified8_641)
    (netCons (netChecked asked8_642 verified8_642)
    (netCons (netChecked asked8_643 verified8_643)
    (netCons (netChecked asked8_644 verified8_644)
    (netCons (netChecked asked8_645 verified8_645)
    (netCons (netChecked asked8_646 verified8_646)
    (netCons (netChecked asked8_647 verified8_647)
    (netCons (netChecked asked8_648 verified8_648)
    (netCons (netChecked asked8_649 verified8_649)
    (netCons (netChecked asked8_650 verified8_650)
    (netCons (netChecked asked8_651 verified8_651)
    (netCons (netChecked asked8_652 verified8_652)
    (netCons (netChecked asked8_653 verified8_653)
    (netCons (netChecked asked8_654 verified8_654)
    (netCons (netChecked asked8_655 verified8_655)
    (netCons (netChecked asked8_656 verified8_656)
    (netCons (netChecked asked8_657 verified8_657)
    (netCons (netChecked asked8_658 verified8_658)
    (netCons (netChecked asked8_659 verified8_659)
    (netCons (netChecked asked8_660 verified8_660)
    (netCons (netChecked asked8_661 verified8_661)
    (netCons (netChecked asked8_662 verified8_662)
    (netCons (netChecked asked8_663 verified8_663)
    (netCons (netChecked asked8_664 verified8_664)
    (netCons (netChecked asked8_665 verified8_665)
    (netCons (netChecked asked8_666 verified8_666)
    (netCons (netChecked asked8_667 verified8_667)
    (netCons (netChecked asked8_668 verified8_668)
    (netCons (netChecked asked8_669 verified8_669)
    (netCons (netChecked asked8_670 verified8_670)
    (netCons (netChecked asked8_671 verified8_671)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

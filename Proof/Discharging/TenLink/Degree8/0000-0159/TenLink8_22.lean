import TenBalance
import TenNet8_704
import NineAskedPack8_22
import TenNet8_705
import TenNet8_706
import TenNet8_707
import TenNet8_708
import TenNet8_709
import TenNet8_710
import TenNet8_711
import TenNet8_712
import TenNet8_713
import TenNet8_714
import TenNet8_715
import TenNet8_716
import TenNet8_717
import TenNet8_718
import TenNet8_719
import TenNet8_720
import TenNet8_721
import TenNet8_722
import TenNet8_723
import TenNet8_724
import TenNet8_725
import TenNet8_726
import TenNet8_727
import TenNet8_728
import TenNet8_729
import TenNet8_730
import TenNet8_731
import TenNet8_732
import TenNet8_733
import TenNet8_734
import TenNet8_735

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_22 : List (List (List Nat)) := [pack8_704,pack8_705,pack8_706,pack8_707,pack8_708,pack8_709,pack8_710,pack8_711,pack8_712,pack8_713,pack8_714,pack8_715,pack8_716,pack8_717,pack8_718,pack8_719,pack8_720,pack8_721,pack8_722,pack8_723,pack8_724,pack8_725,pack8_726,pack8_727,pack8_728,pack8_729,pack8_730,pack8_731,pack8_732,pack8_733,pack8_734,pack8_735]

theorem net8_22 : ∀ w ∈ cluster8_22.flatten, Impossible w :=
    (netCons (netChecked asked8_704 verified8_704)
    (netCons (netChecked asked8_705 verified8_705)
    (netCons (netChecked asked8_706 verified8_706)
    (netCons (netChecked asked8_707 verified8_707)
    (netCons (netChecked asked8_708 verified8_708)
    (netCons (netChecked asked8_709 verified8_709)
    (netCons (netChecked asked8_710 verified8_710)
    (netCons (netChecked asked8_711 verified8_711)
    (netCons (netChecked asked8_712 verified8_712)
    (netCons (netChecked asked8_713 verified8_713)
    (netCons (netChecked asked8_714 verified8_714)
    (netCons (netChecked asked8_715 verified8_715)
    (netCons (netChecked asked8_716 verified8_716)
    (netCons (netChecked asked8_717 verified8_717)
    (netCons (netChecked asked8_718 verified8_718)
    (netCons (netChecked asked8_719 verified8_719)
    (netCons (netChecked asked8_720 verified8_720)
    (netCons (netChecked asked8_721 verified8_721)
    (netCons (netChecked asked8_722 verified8_722)
    (netCons (netChecked asked8_723 verified8_723)
    (netCons (netChecked asked8_724 verified8_724)
    (netCons (netChecked asked8_725 verified8_725)
    (netCons (netChecked asked8_726 verified8_726)
    (netCons (netChecked asked8_727 verified8_727)
    (netCons (netChecked asked8_728 verified8_728)
    (netCons (netChecked asked8_729 verified8_729)
    (netCons (netChecked asked8_730 verified8_730)
    (netCons (netChecked asked8_731 verified8_731)
    (netCons (netChecked asked8_732 verified8_732)
    (netCons (netChecked asked8_733 verified8_733)
    (netCons (netChecked asked8_734 verified8_734)
    (netCons (netChecked asked8_735 verified8_735)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

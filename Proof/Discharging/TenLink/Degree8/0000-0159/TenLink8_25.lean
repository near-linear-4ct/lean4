import TenBalance
import TenNet8_800
import NineAskedPack8_25
import TenNet8_801
import TenNet8_802
import TenNet8_803
import TenNet8_804
import TenNet8_805
import TenNet8_806
import TenNet8_807
import TenNet8_808
import TenNet8_809
import TenNet8_810
import TenNet8_811
import TenNet8_812
import TenNet8_813
import TenNet8_814
import TenNet8_815
import TenNet8_816
import TenNet8_817
import TenNet8_818
import TenNet8_819
import TenNet8_820
import TenNet8_821
import TenNet8_822
import TenNet8_823
import TenNet8_824
import TenNet8_825
import TenNet8_826
import TenNet8_827
import TenNet8_828
import TenNet8_829
import TenNet8_830
import TenNet8_831

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_25 : List (List (List Nat)) := [pack8_800,pack8_801,pack8_802,pack8_803,pack8_804,pack8_805,pack8_806,pack8_807,pack8_808,pack8_809,pack8_810,pack8_811,pack8_812,pack8_813,pack8_814,pack8_815,pack8_816,pack8_817,pack8_818,pack8_819,pack8_820,pack8_821,pack8_822,pack8_823,pack8_824,pack8_825,pack8_826,pack8_827,pack8_828,pack8_829,pack8_830,pack8_831]

theorem net8_25 : ∀ w ∈ cluster8_25.flatten, Impossible w :=
    (netCons (netChecked asked8_800 verified8_800)
    (netCons (netChecked asked8_801 verified8_801)
    (netCons (netChecked asked8_802 verified8_802)
    (netCons (netChecked asked8_803 verified8_803)
    (netCons (netChecked asked8_804 verified8_804)
    (netCons (netChecked asked8_805 verified8_805)
    (netCons (netChecked asked8_806 verified8_806)
    (netCons (netChecked asked8_807 verified8_807)
    (netCons (netChecked asked8_808 verified8_808)
    (netCons (netChecked asked8_809 verified8_809)
    (netCons (netChecked asked8_810 verified8_810)
    (netCons (netChecked asked8_811 verified8_811)
    (netCons (netChecked asked8_812 verified8_812)
    (netCons (netChecked asked8_813 verified8_813)
    (netCons (netChecked asked8_814 verified8_814)
    (netCons (netChecked asked8_815 verified8_815)
    (netCons (netChecked asked8_816 verified8_816)
    (netCons (netChecked asked8_817 verified8_817)
    (netCons (netChecked asked8_818 verified8_818)
    (netCons (netChecked asked8_819 verified8_819)
    (netCons (netChecked asked8_820 verified8_820)
    (netCons (netChecked asked8_821 verified8_821)
    (netCons (netChecked asked8_822 verified8_822)
    (netCons (netChecked asked8_823 verified8_823)
    (netCons (netChecked asked8_824 verified8_824)
    (netCons (netChecked asked8_825 verified8_825)
    (netCons (netChecked asked8_826 verified8_826)
    (netCons (netChecked asked8_827 verified8_827)
    (netCons (netChecked asked8_828 verified8_828)
    (netCons (netChecked asked8_829 verified8_829)
    (netCons (netChecked asked8_830 verified8_830)
    (netCons (netChecked asked8_831 verified8_831)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

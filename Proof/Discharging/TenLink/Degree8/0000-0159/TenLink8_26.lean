import TenBalance
import TenNet8_832
import NineAskedPack8_26
import TenNet8_833
import TenNet8_834
import TenNet8_835
import TenNet8_836
import TenNet8_837
import TenNet8_838
import TenNet8_839
import TenNet8_840
import TenNet8_841
import TenNet8_842
import TenNet8_843
import TenNet8_844
import TenNet8_845
import TenNet8_846
import TenNet8_847
import TenNet8_848
import TenNet8_849
import TenNet8_850
import TenNet8_851
import TenNet8_852
import TenNet8_853
import TenNet8_854
import TenNet8_855
import TenNet8_856
import TenNet8_857
import TenNet8_858
import TenNet8_859
import TenNet8_860
import TenNet8_861
import TenNet8_862
import TenNet8_863

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_26 : List (List (List Nat)) := [pack8_832,pack8_833,pack8_834,pack8_835,pack8_836,pack8_837,pack8_838,pack8_839,pack8_840,pack8_841,pack8_842,pack8_843,pack8_844,pack8_845,pack8_846,pack8_847,pack8_848,pack8_849,pack8_850,pack8_851,pack8_852,pack8_853,pack8_854,pack8_855,pack8_856,pack8_857,pack8_858,pack8_859,pack8_860,pack8_861,pack8_862,pack8_863]

theorem net8_26 : ∀ w ∈ cluster8_26.flatten, Impossible w :=
    (netCons (netChecked asked8_832 verified8_832)
    (netCons (netChecked asked8_833 verified8_833)
    (netCons (netChecked asked8_834 verified8_834)
    (netCons (netChecked asked8_835 verified8_835)
    (netCons (netChecked asked8_836 verified8_836)
    (netCons (netChecked asked8_837 verified8_837)
    (netCons (netChecked asked8_838 verified8_838)
    (netCons (netChecked asked8_839 verified8_839)
    (netCons (netChecked asked8_840 verified8_840)
    (netCons (netChecked asked8_841 verified8_841)
    (netCons (netChecked asked8_842 verified8_842)
    (netCons (netChecked asked8_843 verified8_843)
    (netCons (netChecked asked8_844 verified8_844)
    (netCons (netChecked asked8_845 verified8_845)
    (netCons (netChecked asked8_846 verified8_846)
    (netCons (netChecked asked8_847 verified8_847)
    (netCons (netChecked asked8_848 verified8_848)
    (netCons (netChecked asked8_849 verified8_849)
    (netCons (netChecked asked8_850 verified8_850)
    (netCons (netChecked asked8_851 verified8_851)
    (netCons (netChecked asked8_852 verified8_852)
    (netCons (netChecked asked8_853 verified8_853)
    (netCons (netChecked asked8_854 verified8_854)
    (netCons (netChecked asked8_855 verified8_855)
    (netCons (netChecked asked8_856 verified8_856)
    (netCons (netChecked asked8_857 verified8_857)
    (netCons (netChecked asked8_858 verified8_858)
    (netCons (netChecked asked8_859 verified8_859)
    (netCons (netChecked asked8_860 verified8_860)
    (netCons (netChecked asked8_861 verified8_861)
    (netCons (netChecked asked8_862 verified8_862)
    (netCons (netChecked asked8_863 verified8_863)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

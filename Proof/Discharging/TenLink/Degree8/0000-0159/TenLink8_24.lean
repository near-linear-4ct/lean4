import TenBalance
import TenNet8_768
import NineAskedPack8_24
import TenNet8_769
import TenNet8_770
import TenNet8_771
import TenNet8_772
import TenNet8_773
import TenNet8_774
import TenNet8_775
import TenNet8_776
import TenNet8_777
import TenNet8_778
import TenNet8_779
import TenNet8_780
import TenNet8_781
import TenNet8_782
import TenNet8_783
import TenNet8_784
import TenNet8_785
import TenNet8_786
import TenNet8_787
import TenNet8_788
import TenNet8_789
import TenNet8_790
import TenNet8_791
import TenNet8_792
import TenNet8_793
import TenNet8_794
import TenNet8_795
import TenNet8_796
import TenNet8_797
import TenNet8_798
import TenNet8_799

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_24 : List (List (List Nat)) := [pack8_768,pack8_769,pack8_770,pack8_771,pack8_772,pack8_773,pack8_774,pack8_775,pack8_776,pack8_777,pack8_778,pack8_779,pack8_780,pack8_781,pack8_782,pack8_783,pack8_784,pack8_785,pack8_786,pack8_787,pack8_788,pack8_789,pack8_790,pack8_791,pack8_792,pack8_793,pack8_794,pack8_795,pack8_796,pack8_797,pack8_798,pack8_799]

theorem net8_24 : ∀ w ∈ cluster8_24.flatten, Impossible w :=
    (netCons (netChecked asked8_768 verified8_768)
    (netCons (netChecked asked8_769 verified8_769)
    (netCons (netChecked asked8_770 verified8_770)
    (netCons (netChecked asked8_771 verified8_771)
    (netCons (netChecked asked8_772 verified8_772)
    (netCons (netChecked asked8_773 verified8_773)
    (netCons (netChecked asked8_774 verified8_774)
    (netCons (netChecked asked8_775 verified8_775)
    (netCons (netChecked asked8_776 verified8_776)
    (netCons (netChecked asked8_777 verified8_777)
    (netCons (netChecked asked8_778 verified8_778)
    (netCons (netChecked asked8_779 verified8_779)
    (netCons (netChecked asked8_780 verified8_780)
    (netCons (netChecked asked8_781 verified8_781)
    (netCons (netChecked asked8_782 verified8_782)
    (netCons (netChecked asked8_783 verified8_783)
    (netCons (netChecked asked8_784 verified8_784)
    (netCons (netChecked asked8_785 verified8_785)
    (netCons (netChecked asked8_786 verified8_786)
    (netCons (netChecked asked8_787 verified8_787)
    (netCons (netChecked asked8_788 verified8_788)
    (netCons (netChecked asked8_789 verified8_789)
    (netCons (netChecked asked8_790 verified8_790)
    (netCons (netChecked asked8_791 verified8_791)
    (netCons (netChecked asked8_792 verified8_792)
    (netCons (netChecked asked8_793 verified8_793)
    (netCons (netChecked asked8_794 verified8_794)
    (netCons (netChecked asked8_795 verified8_795)
    (netCons (netChecked asked8_796 verified8_796)
    (netCons (netChecked asked8_797 verified8_797)
    (netCons (netChecked asked8_798 verified8_798)
    (netCons (netChecked asked8_799 verified8_799)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

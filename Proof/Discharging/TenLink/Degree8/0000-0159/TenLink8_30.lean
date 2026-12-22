import TenBalance
import TenNet8_960
import NineAskedPack8_30
import TenNet8_961
import TenNet8_962
import TenNet8_963
import TenNet8_964
import TenNet8_965
import TenNet8_966
import TenNet8_967
import TenNet8_968
import TenNet8_969
import TenNet8_970
import TenNet8_971
import TenNet8_972
import TenNet8_973
import TenNet8_974
import TenNet8_975
import TenNet8_976
import TenNet8_977
import TenNet8_978
import TenNet8_979
import TenNet8_980
import TenNet8_981
import TenNet8_982
import TenNet8_983
import TenNet8_984
import TenNet8_985
import TenNet8_986
import TenNet8_987
import TenNet8_988
import TenNet8_989
import TenNet8_990
import TenNet8_991

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_30 : List (List (List Nat)) := [pack8_960,pack8_961,pack8_962,pack8_963,pack8_964,pack8_965,pack8_966,pack8_967,pack8_968,pack8_969,pack8_970,pack8_971,pack8_972,pack8_973,pack8_974,pack8_975,pack8_976,pack8_977,pack8_978,pack8_979,pack8_980,pack8_981,pack8_982,pack8_983,pack8_984,pack8_985,pack8_986,pack8_987,pack8_988,pack8_989,pack8_990,pack8_991]

theorem net8_30 : ∀ w ∈ cluster8_30.flatten, Impossible w :=
    (netCons (netChecked asked8_960 verified8_960)
    (netCons (netChecked asked8_961 verified8_961)
    (netCons (netChecked asked8_962 verified8_962)
    (netCons (netChecked asked8_963 verified8_963)
    (netCons (netChecked asked8_964 verified8_964)
    (netCons (netChecked asked8_965 verified8_965)
    (netCons (netChecked asked8_966 verified8_966)
    (netCons (netChecked asked8_967 verified8_967)
    (netCons (netChecked asked8_968 verified8_968)
    (netCons (netChecked asked8_969 verified8_969)
    (netCons (netChecked asked8_970 verified8_970)
    (netCons (netChecked asked8_971 verified8_971)
    (netCons (netChecked asked8_972 verified8_972)
    (netCons (netChecked asked8_973 verified8_973)
    (netCons (netChecked asked8_974 verified8_974)
    (netCons (netChecked asked8_975 verified8_975)
    (netCons (netChecked asked8_976 verified8_976)
    (netCons (netChecked asked8_977 verified8_977)
    (netCons (netChecked asked8_978 verified8_978)
    (netCons (netChecked asked8_979 verified8_979)
    (netCons (netChecked asked8_980 verified8_980)
    (netCons (netChecked asked8_981 verified8_981)
    (netCons (netChecked asked8_982 verified8_982)
    (netCons (netChecked asked8_983 verified8_983)
    (netCons (netChecked asked8_984 verified8_984)
    (netCons (netChecked asked8_985 verified8_985)
    (netCons (netChecked asked8_986 verified8_986)
    (netCons (netChecked asked8_987 verified8_987)
    (netCons (netChecked asked8_988 verified8_988)
    (netCons (netChecked asked8_989 verified8_989)
    (netCons (netChecked asked8_990 verified8_990)
    (netCons (netChecked asked8_991 verified8_991)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

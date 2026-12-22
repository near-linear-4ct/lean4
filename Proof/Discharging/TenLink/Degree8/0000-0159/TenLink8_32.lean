import TenBalance
import TenNet8_1024
import NineAskedPack8_32
import TenNet8_1025
import TenNet8_1026
import TenNet8_1027
import TenNet8_1028
import TenNet8_1029
import TenNet8_1030
import TenNet8_1031
import TenNet8_1032
import TenNet8_1033
import TenNet8_1034
import TenNet8_1035
import TenNet8_1036
import TenNet8_1037
import TenNet8_1038
import TenNet8_1039
import TenNet8_1040
import TenNet8_1041
import TenNet8_1042
import TenNet8_1043
import TenNet8_1044
import TenNet8_1045
import TenNet8_1046
import TenNet8_1047
import TenNet8_1048
import TenNet8_1049
import TenNet8_1050
import TenNet8_1051
import TenNet8_1052
import TenNet8_1053
import TenNet8_1054
import TenNet8_1055

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_32 : List (List (List Nat)) := [pack8_1024,pack8_1025,pack8_1026,pack8_1027,pack8_1028,pack8_1029,pack8_1030,pack8_1031,pack8_1032,pack8_1033,pack8_1034,pack8_1035,pack8_1036,pack8_1037,pack8_1038,pack8_1039,pack8_1040,pack8_1041,pack8_1042,pack8_1043,pack8_1044,pack8_1045,pack8_1046,pack8_1047,pack8_1048,pack8_1049,pack8_1050,pack8_1051,pack8_1052,pack8_1053,pack8_1054,pack8_1055]

theorem net8_32 : ∀ w ∈ cluster8_32.flatten, Impossible w :=
    (netCons (netChecked asked8_1024 verified8_1024)
    (netCons (netChecked asked8_1025 verified8_1025)
    (netCons (netChecked asked8_1026 verified8_1026)
    (netCons (netChecked asked8_1027 verified8_1027)
    (netCons (netChecked asked8_1028 verified8_1028)
    (netCons (netChecked asked8_1029 verified8_1029)
    (netCons (netChecked asked8_1030 verified8_1030)
    (netCons (netChecked asked8_1031 verified8_1031)
    (netCons (netChecked asked8_1032 verified8_1032)
    (netCons (netChecked asked8_1033 verified8_1033)
    (netCons (netChecked asked8_1034 verified8_1034)
    (netCons (netChecked asked8_1035 verified8_1035)
    (netCons (netChecked asked8_1036 verified8_1036)
    (netCons (netChecked asked8_1037 verified8_1037)
    (netCons (netChecked asked8_1038 verified8_1038)
    (netCons (netChecked asked8_1039 verified8_1039)
    (netCons (netChecked asked8_1040 verified8_1040)
    (netCons (netChecked asked8_1041 verified8_1041)
    (netCons (netChecked asked8_1042 verified8_1042)
    (netCons (netChecked asked8_1043 verified8_1043)
    (netCons (netChecked asked8_1044 verified8_1044)
    (netCons (netChecked asked8_1045 verified8_1045)
    (netCons (netChecked asked8_1046 verified8_1046)
    (netCons (netChecked asked8_1047 verified8_1047)
    (netCons (netChecked asked8_1048 verified8_1048)
    (netCons (netChecked asked8_1049 verified8_1049)
    (netCons (netChecked asked8_1050 verified8_1050)
    (netCons (netChecked asked8_1051 verified8_1051)
    (netCons (netChecked asked8_1052 verified8_1052)
    (netCons (netChecked asked8_1053 verified8_1053)
    (netCons (netChecked asked8_1054 verified8_1054)
    (netCons (netChecked asked8_1055 verified8_1055)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree

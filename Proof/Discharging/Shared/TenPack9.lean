import Remaining
import TenBound
import TenCert9_0
import TenCert9_1
import TenCert9_2
import TenCert9_3
import TenCert9_4
import TenCert9_5
import TenCert9_6
import TenCert9_7
import TenCert9_8
import TenCert9_9
import TenCert9_10
import TenCert9_11
import TenCert9_12
import TenCert9_13
import TenCert9_14
import TenCert9_15
import TenCert9_16
import TenCert9_17
import TenCert9_18
import TenCert9_19
import TenCert9_20
import TenCert9_21
import TenCert9_22
import TenCert9_23
import TenCert9_24
import TenCert9_25
import TenCert9_26
import TenCert9_27
import TenCert9_28
import TenCert9_29
import TenCert9_30
import TenCert9_31
import TenCert9_32
import TenCert9_33
import TenCert9_34
import TenCert9_35
import TenCert9_36
import TenCert9_37
import TenCert9_38
import TenCert9_39
import TenCert9_40
import TenCert9_41
import TenCert9_42
import TenCert9_43
import TenCert9_44
import TenCert9_45
import TenCert9_46
import TenCert9_47
import TenCert9_48
import TenCert9_49
import TenCert9_50
import TenCert9_51
import TenCert9_52
import TenCert9_53
import TenCert9_54
import TenCert9_55
import TenCert9_56
import TenCert9_57
import TenCert9_58
import TenCert9_59
import TenCert9_60
import TenCert9_61
import TenCert9_62
import TenCert9_63
import TenCert9_64
import TenCert9_65
import TenCert9_66
import TenCert9_67
import TenCert9_68
import TenCert9_69
import TenCert9_70
import TenCert9_71
import TenCert9_72
import TenCert9_73
import TenCert9_74
import TenCert9_75
import TenCert9_76
import TenCert9_77
import TenCert9_78
import TenCert9_79
import TenCert9_80
import TenCert9_81
import TenCert9_82
import TenCert9_83
import TenCert9_84
import TenCert9_85
import TenCert9_86
import TenCert9_87
import TenCert9_88
import TenCert9_89
import TenCert9_90
import TenCert9_91
import TenCert9_92
import TenCert9_93
import TenCert9_94
import TenCert9_95
import TenCert9_96
import TenCert9_97
import TenCert9_98
import TenCert9_99
import TenCert9_100
import TenCert9_101
import TenCert9_102
import TenCert9_103
import TenCert9_104
import TenCert9_105
import TenCert9_106
import TenCert9_107
import TenCert9_108
import TenCert9_109
import TenCert9_110
import TenCert9_111
import TenCert9_112
import TenCert9_113
import TenCert9_114
import TenCert9_115
import TenCert9_116
import TenCert9_117
import TenCert9_118
import TenCert9_119
import TenCert9_120
import TenCert9_121
import TenCert9_122
import TenCert9_123
import TenCert9_124
import TenCert9_125
import TenCert9_126
import TenCert9_127
import TenCert9_128
import TenCert9_129
import TenCert9_130
import TenCert9_131
import TenCert9_132
import TenCert9_133
import TenCert9_134
import TenCert9_135

namespace DFlat.Structure
open Plane Rules Rules.Wheel Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000

variable {n e f : Nat} {G : Plane.Rotation n e f} {x : Fin (n+1)}

theorem nine_from_safe
    (a0 : asks9_0.length = pack9_0.length ∧
      ∀ p ∈ pack9_0.zip asks9_0, Safe p.1 p.2)
    (a1 : asks9_1.length = pack9_1.length ∧
      ∀ p ∈ pack9_1.zip asks9_1, Safe p.1 p.2)
    (a2 : asks9_2.length = pack9_2.length ∧
      ∀ p ∈ pack9_2.zip asks9_2, Safe p.1 p.2)
    (a3 : asks9_3.length = pack9_3.length ∧
      ∀ p ∈ pack9_3.zip asks9_3, Safe p.1 p.2)
    (a4 : asks9_4.length = pack9_4.length ∧
      ∀ p ∈ pack9_4.zip asks9_4, Safe p.1 p.2)
    (a5 : asks9_5.length = pack9_5.length ∧
      ∀ p ∈ pack9_5.zip asks9_5, Safe p.1 p.2)
    (a6 : asks9_6.length = pack9_6.length ∧
      ∀ p ∈ pack9_6.zip asks9_6, Safe p.1 p.2)
    (a7 : asks9_7.length = pack9_7.length ∧
      ∀ p ∈ pack9_7.zip asks9_7, Safe p.1 p.2)
    (a8 : asks9_8.length = pack9_8.length ∧
      ∀ p ∈ pack9_8.zip asks9_8, Safe p.1 p.2)
    (a9 : asks9_9.length = pack9_9.length ∧
      ∀ p ∈ pack9_9.zip asks9_9, Safe p.1 p.2)
    (a10 : asks9_10.length = pack9_10.length ∧
      ∀ p ∈ pack9_10.zip asks9_10, Safe p.1 p.2)
    (a11 : asks9_11.length = pack9_11.length ∧
      ∀ p ∈ pack9_11.zip asks9_11, Safe p.1 p.2)
    (a12 : asks9_12.length = pack9_12.length ∧
      ∀ p ∈ pack9_12.zip asks9_12, Safe p.1 p.2)
    (a13 : asks9_13.length = pack9_13.length ∧
      ∀ p ∈ pack9_13.zip asks9_13, Safe p.1 p.2)
    (a14 : asks9_14.length = pack9_14.length ∧
      ∀ p ∈ pack9_14.zip asks9_14, Safe p.1 p.2)
    (a15 : asks9_15.length = pack9_15.length ∧
      ∀ p ∈ pack9_15.zip asks9_15, Safe p.1 p.2)
    (a16 : asks9_16.length = pack9_16.length ∧
      ∀ p ∈ pack9_16.zip asks9_16, Safe p.1 p.2)
    (a17 : asks9_17.length = pack9_17.length ∧
      ∀ p ∈ pack9_17.zip asks9_17, Safe p.1 p.2)
    (a18 : asks9_18.length = pack9_18.length ∧
      ∀ p ∈ pack9_18.zip asks9_18, Safe p.1 p.2)
    (a19 : asks9_19.length = pack9_19.length ∧
      ∀ p ∈ pack9_19.zip asks9_19, Safe p.1 p.2)
    (a20 : asks9_20.length = pack9_20.length ∧
      ∀ p ∈ pack9_20.zip asks9_20, Safe p.1 p.2)
    (a21 : asks9_21.length = pack9_21.length ∧
      ∀ p ∈ pack9_21.zip asks9_21, Safe p.1 p.2)
    (a22 : asks9_22.length = pack9_22.length ∧
      ∀ p ∈ pack9_22.zip asks9_22, Safe p.1 p.2)
    (a23 : asks9_23.length = pack9_23.length ∧
      ∀ p ∈ pack9_23.zip asks9_23, Safe p.1 p.2)
    (a24 : asks9_24.length = pack9_24.length ∧
      ∀ p ∈ pack9_24.zip asks9_24, Safe p.1 p.2)
    (a25 : asks9_25.length = pack9_25.length ∧
      ∀ p ∈ pack9_25.zip asks9_25, Safe p.1 p.2)
    (a26 : asks9_26.length = pack9_26.length ∧
      ∀ p ∈ pack9_26.zip asks9_26, Safe p.1 p.2)
    (a27 : asks9_27.length = pack9_27.length ∧
      ∀ p ∈ pack9_27.zip asks9_27, Safe p.1 p.2)
    (a28 : asks9_28.length = pack9_28.length ∧
      ∀ p ∈ pack9_28.zip asks9_28, Safe p.1 p.2)
    (a29 : asks9_29.length = pack9_29.length ∧
      ∀ p ∈ pack9_29.zip asks9_29, Safe p.1 p.2)
    (a30 : asks9_30.length = pack9_30.length ∧
      ∀ p ∈ pack9_30.zip asks9_30, Safe p.1 p.2)
    (a31 : asks9_31.length = pack9_31.length ∧
      ∀ p ∈ pack9_31.zip asks9_31, Safe p.1 p.2)
    (a32 : asks9_32.length = pack9_32.length ∧
      ∀ p ∈ pack9_32.zip asks9_32, Safe p.1 p.2)
    (a33 : asks9_33.length = pack9_33.length ∧
      ∀ p ∈ pack9_33.zip asks9_33, Safe p.1 p.2)
    (a34 : asks9_34.length = pack9_34.length ∧
      ∀ p ∈ pack9_34.zip asks9_34, Safe p.1 p.2)
    (a35 : asks9_35.length = pack9_35.length ∧
      ∀ p ∈ pack9_35.zip asks9_35, Safe p.1 p.2)
    (a36 : asks9_36.length = pack9_36.length ∧
      ∀ p ∈ pack9_36.zip asks9_36, Safe p.1 p.2)
    (a37 : asks9_37.length = pack9_37.length ∧
      ∀ p ∈ pack9_37.zip asks9_37, Safe p.1 p.2)
    (a38 : asks9_38.length = pack9_38.length ∧
      ∀ p ∈ pack9_38.zip asks9_38, Safe p.1 p.2)
    (a39 : asks9_39.length = pack9_39.length ∧
      ∀ p ∈ pack9_39.zip asks9_39, Safe p.1 p.2)
    (a40 : asks9_40.length = pack9_40.length ∧
      ∀ p ∈ pack9_40.zip asks9_40, Safe p.1 p.2)
    (a41 : asks9_41.length = pack9_41.length ∧
      ∀ p ∈ pack9_41.zip asks9_41, Safe p.1 p.2)
    (a42 : asks9_42.length = pack9_42.length ∧
      ∀ p ∈ pack9_42.zip asks9_42, Safe p.1 p.2)
    (a43 : asks9_43.length = pack9_43.length ∧
      ∀ p ∈ pack9_43.zip asks9_43, Safe p.1 p.2)
    (a44 : asks9_44.length = pack9_44.length ∧
      ∀ p ∈ pack9_44.zip asks9_44, Safe p.1 p.2)
    (a45 : asks9_45.length = pack9_45.length ∧
      ∀ p ∈ pack9_45.zip asks9_45, Safe p.1 p.2)
    (a46 : asks9_46.length = pack9_46.length ∧
      ∀ p ∈ pack9_46.zip asks9_46, Safe p.1 p.2)
    (a47 : asks9_47.length = pack9_47.length ∧
      ∀ p ∈ pack9_47.zip asks9_47, Safe p.1 p.2)
    (a48 : asks9_48.length = pack9_48.length ∧
      ∀ p ∈ pack9_48.zip asks9_48, Safe p.1 p.2)
    (a49 : asks9_49.length = pack9_49.length ∧
      ∀ p ∈ pack9_49.zip asks9_49, Safe p.1 p.2)
    (a50 : asks9_50.length = pack9_50.length ∧
      ∀ p ∈ pack9_50.zip asks9_50, Safe p.1 p.2)
    (a51 : asks9_51.length = pack9_51.length ∧
      ∀ p ∈ pack9_51.zip asks9_51, Safe p.1 p.2)
    (a52 : asks9_52.length = pack9_52.length ∧
      ∀ p ∈ pack9_52.zip asks9_52, Safe p.1 p.2)
    (a53 : asks9_53.length = pack9_53.length ∧
      ∀ p ∈ pack9_53.zip asks9_53, Safe p.1 p.2)
    (a54 : asks9_54.length = pack9_54.length ∧
      ∀ p ∈ pack9_54.zip asks9_54, Safe p.1 p.2)
    (a55 : asks9_55.length = pack9_55.length ∧
      ∀ p ∈ pack9_55.zip asks9_55, Safe p.1 p.2)
    (a56 : asks9_56.length = pack9_56.length ∧
      ∀ p ∈ pack9_56.zip asks9_56, Safe p.1 p.2)
    (a57 : asks9_57.length = pack9_57.length ∧
      ∀ p ∈ pack9_57.zip asks9_57, Safe p.1 p.2)
    (a58 : asks9_58.length = pack9_58.length ∧
      ∀ p ∈ pack9_58.zip asks9_58, Safe p.1 p.2)
    (a59 : asks9_59.length = pack9_59.length ∧
      ∀ p ∈ pack9_59.zip asks9_59, Safe p.1 p.2)
    (a60 : asks9_60.length = pack9_60.length ∧
      ∀ p ∈ pack9_60.zip asks9_60, Safe p.1 p.2)
    (a61 : asks9_61.length = pack9_61.length ∧
      ∀ p ∈ pack9_61.zip asks9_61, Safe p.1 p.2)
    (a62 : asks9_62.length = pack9_62.length ∧
      ∀ p ∈ pack9_62.zip asks9_62, Safe p.1 p.2)
    (a63 : asks9_63.length = pack9_63.length ∧
      ∀ p ∈ pack9_63.zip asks9_63, Safe p.1 p.2)
    (a64 : asks9_64.length = pack9_64.length ∧
      ∀ p ∈ pack9_64.zip asks9_64, Safe p.1 p.2)
    (a65 : asks9_65.length = pack9_65.length ∧
      ∀ p ∈ pack9_65.zip asks9_65, Safe p.1 p.2)
    (a66 : asks9_66.length = pack9_66.length ∧
      ∀ p ∈ pack9_66.zip asks9_66, Safe p.1 p.2)
    (a67 : asks9_67.length = pack9_67.length ∧
      ∀ p ∈ pack9_67.zip asks9_67, Safe p.1 p.2)
    (a68 : asks9_68.length = pack9_68.length ∧
      ∀ p ∈ pack9_68.zip asks9_68, Safe p.1 p.2)
    (a69 : asks9_69.length = pack9_69.length ∧
      ∀ p ∈ pack9_69.zip asks9_69, Safe p.1 p.2)
    (a70 : asks9_70.length = pack9_70.length ∧
      ∀ p ∈ pack9_70.zip asks9_70, Safe p.1 p.2)
    (a71 : asks9_71.length = pack9_71.length ∧
      ∀ p ∈ pack9_71.zip asks9_71, Safe p.1 p.2)
    (a72 : asks9_72.length = pack9_72.length ∧
      ∀ p ∈ pack9_72.zip asks9_72, Safe p.1 p.2)
    (a73 : asks9_73.length = pack9_73.length ∧
      ∀ p ∈ pack9_73.zip asks9_73, Safe p.1 p.2)
    (a74 : asks9_74.length = pack9_74.length ∧
      ∀ p ∈ pack9_74.zip asks9_74, Safe p.1 p.2)
    (a75 : asks9_75.length = pack9_75.length ∧
      ∀ p ∈ pack9_75.zip asks9_75, Safe p.1 p.2)
    (a76 : asks9_76.length = pack9_76.length ∧
      ∀ p ∈ pack9_76.zip asks9_76, Safe p.1 p.2)
    (a77 : asks9_77.length = pack9_77.length ∧
      ∀ p ∈ pack9_77.zip asks9_77, Safe p.1 p.2)
    (a78 : asks9_78.length = pack9_78.length ∧
      ∀ p ∈ pack9_78.zip asks9_78, Safe p.1 p.2)
    (a79 : asks9_79.length = pack9_79.length ∧
      ∀ p ∈ pack9_79.zip asks9_79, Safe p.1 p.2)
    (a80 : asks9_80.length = pack9_80.length ∧
      ∀ p ∈ pack9_80.zip asks9_80, Safe p.1 p.2)
    (a81 : asks9_81.length = pack9_81.length ∧
      ∀ p ∈ pack9_81.zip asks9_81, Safe p.1 p.2)
    (a82 : asks9_82.length = pack9_82.length ∧
      ∀ p ∈ pack9_82.zip asks9_82, Safe p.1 p.2)
    (a83 : asks9_83.length = pack9_83.length ∧
      ∀ p ∈ pack9_83.zip asks9_83, Safe p.1 p.2)
    (a84 : asks9_84.length = pack9_84.length ∧
      ∀ p ∈ pack9_84.zip asks9_84, Safe p.1 p.2)
    (a85 : asks9_85.length = pack9_85.length ∧
      ∀ p ∈ pack9_85.zip asks9_85, Safe p.1 p.2)
    (a86 : asks9_86.length = pack9_86.length ∧
      ∀ p ∈ pack9_86.zip asks9_86, Safe p.1 p.2)
    (a87 : asks9_87.length = pack9_87.length ∧
      ∀ p ∈ pack9_87.zip asks9_87, Safe p.1 p.2)
    (a88 : asks9_88.length = pack9_88.length ∧
      ∀ p ∈ pack9_88.zip asks9_88, Safe p.1 p.2)
    (a89 : asks9_89.length = pack9_89.length ∧
      ∀ p ∈ pack9_89.zip asks9_89, Safe p.1 p.2)
    (a90 : asks9_90.length = pack9_90.length ∧
      ∀ p ∈ pack9_90.zip asks9_90, Safe p.1 p.2)
    (a91 : asks9_91.length = pack9_91.length ∧
      ∀ p ∈ pack9_91.zip asks9_91, Safe p.1 p.2)
    (a92 : asks9_92.length = pack9_92.length ∧
      ∀ p ∈ pack9_92.zip asks9_92, Safe p.1 p.2)
    (a93 : asks9_93.length = pack9_93.length ∧
      ∀ p ∈ pack9_93.zip asks9_93, Safe p.1 p.2)
    (a94 : asks9_94.length = pack9_94.length ∧
      ∀ p ∈ pack9_94.zip asks9_94, Safe p.1 p.2)
    (a95 : asks9_95.length = pack9_95.length ∧
      ∀ p ∈ pack9_95.zip asks9_95, Safe p.1 p.2)
    (a96 : asks9_96.length = pack9_96.length ∧
      ∀ p ∈ pack9_96.zip asks9_96, Safe p.1 p.2)
    (a97 : asks9_97.length = pack9_97.length ∧
      ∀ p ∈ pack9_97.zip asks9_97, Safe p.1 p.2)
    (a98 : asks9_98.length = pack9_98.length ∧
      ∀ p ∈ pack9_98.zip asks9_98, Safe p.1 p.2)
    (a99 : asks9_99.length = pack9_99.length ∧
      ∀ p ∈ pack9_99.zip asks9_99, Safe p.1 p.2)
    (a100 : asks9_100.length = pack9_100.length ∧
      ∀ p ∈ pack9_100.zip asks9_100, Safe p.1 p.2)
    (a101 : asks9_101.length = pack9_101.length ∧
      ∀ p ∈ pack9_101.zip asks9_101, Safe p.1 p.2)
    (a102 : asks9_102.length = pack9_102.length ∧
      ∀ p ∈ pack9_102.zip asks9_102, Safe p.1 p.2)
    (a103 : asks9_103.length = pack9_103.length ∧
      ∀ p ∈ pack9_103.zip asks9_103, Safe p.1 p.2)
    (a104 : asks9_104.length = pack9_104.length ∧
      ∀ p ∈ pack9_104.zip asks9_104, Safe p.1 p.2)
    (a105 : asks9_105.length = pack9_105.length ∧
      ∀ p ∈ pack9_105.zip asks9_105, Safe p.1 p.2)
    (a106 : asks9_106.length = pack9_106.length ∧
      ∀ p ∈ pack9_106.zip asks9_106, Safe p.1 p.2)
    (a107 : asks9_107.length = pack9_107.length ∧
      ∀ p ∈ pack9_107.zip asks9_107, Safe p.1 p.2)
    (a108 : asks9_108.length = pack9_108.length ∧
      ∀ p ∈ pack9_108.zip asks9_108, Safe p.1 p.2)
    (a109 : asks9_109.length = pack9_109.length ∧
      ∀ p ∈ pack9_109.zip asks9_109, Safe p.1 p.2)
    (a110 : asks9_110.length = pack9_110.length ∧
      ∀ p ∈ pack9_110.zip asks9_110, Safe p.1 p.2)
    (a111 : asks9_111.length = pack9_111.length ∧
      ∀ p ∈ pack9_111.zip asks9_111, Safe p.1 p.2)
    (a112 : asks9_112.length = pack9_112.length ∧
      ∀ p ∈ pack9_112.zip asks9_112, Safe p.1 p.2)
    (a113 : asks9_113.length = pack9_113.length ∧
      ∀ p ∈ pack9_113.zip asks9_113, Safe p.1 p.2)
    (a114 : asks9_114.length = pack9_114.length ∧
      ∀ p ∈ pack9_114.zip asks9_114, Safe p.1 p.2)
    (a115 : asks9_115.length = pack9_115.length ∧
      ∀ p ∈ pack9_115.zip asks9_115, Safe p.1 p.2)
    (a116 : asks9_116.length = pack9_116.length ∧
      ∀ p ∈ pack9_116.zip asks9_116, Safe p.1 p.2)
    (a117 : asks9_117.length = pack9_117.length ∧
      ∀ p ∈ pack9_117.zip asks9_117, Safe p.1 p.2)
    (a118 : asks9_118.length = pack9_118.length ∧
      ∀ p ∈ pack9_118.zip asks9_118, Safe p.1 p.2)
    (a119 : asks9_119.length = pack9_119.length ∧
      ∀ p ∈ pack9_119.zip asks9_119, Safe p.1 p.2)
    (a120 : asks9_120.length = pack9_120.length ∧
      ∀ p ∈ pack9_120.zip asks9_120, Safe p.1 p.2)
    (a121 : asks9_121.length = pack9_121.length ∧
      ∀ p ∈ pack9_121.zip asks9_121, Safe p.1 p.2)
    (a122 : asks9_122.length = pack9_122.length ∧
      ∀ p ∈ pack9_122.zip asks9_122, Safe p.1 p.2)
    (a123 : asks9_123.length = pack9_123.length ∧
      ∀ p ∈ pack9_123.zip asks9_123, Safe p.1 p.2)
    (a124 : asks9_124.length = pack9_124.length ∧
      ∀ p ∈ pack9_124.zip asks9_124, Safe p.1 p.2)
    (a125 : asks9_125.length = pack9_125.length ∧
      ∀ p ∈ pack9_125.zip asks9_125, Safe p.1 p.2)
    (a126 : asks9_126.length = pack9_126.length ∧
      ∀ p ∈ pack9_126.zip asks9_126, Safe p.1 p.2)
    (a127 : asks9_127.length = pack9_127.length ∧
      ∀ p ∈ pack9_127.zip asks9_127, Safe p.1 p.2)
    (a128 : asks9_128.length = pack9_128.length ∧
      ∀ p ∈ pack9_128.zip asks9_128, Safe p.1 p.2)
    (a129 : asks9_129.length = pack9_129.length ∧
      ∀ p ∈ pack9_129.zip asks9_129, Safe p.1 p.2)
    (a130 : asks9_130.length = pack9_130.length ∧
      ∀ p ∈ pack9_130.zip asks9_130, Safe p.1 p.2)
    (a131 : asks9_131.length = pack9_131.length ∧
      ∀ p ∈ pack9_131.zip asks9_131, Safe p.1 p.2)
    (a132 : asks9_132.length = pack9_132.length ∧
      ∀ p ∈ pack9_132.zip asks9_132, Safe p.1 p.2)
    (a133 : asks9_133.length = pack9_133.length ∧
      ∀ p ∈ pack9_133.zip asks9_133, Safe p.1 p.2)
    (a134 : asks9_134.length = pack9_134.length ∧
      ∀ p ∈ pack9_134.zip asks9_134, Safe p.1 p.2)
    (a135 : asks9_135.length = pack9_135.length ∧
      ∀ p ∈ pack9_135.zip asks9_135, Safe p.1 p.2)
    (t : G.Triangulated)
    (deg : t.graph.degree x = 9) (pos : 0 ≤ t.graph.finalCharge (phi t) x) :
    found G (t.graph.Ball x 2) := by
  have hits : ∀ w ∈ packs9.flatten, Tree.Excluded w :=
    (Tree.packCons (Tree.pack a0 certified9_0)
    (Tree.packCons (Tree.pack a1 certified9_1)
    (Tree.packCons (Tree.pack a2 certified9_2)
    (Tree.packCons (Tree.pack a3 certified9_3)
    (Tree.packCons (Tree.pack a4 certified9_4)
    (Tree.packCons (Tree.pack a5 certified9_5)
    (Tree.packCons (Tree.pack a6 certified9_6)
    (Tree.packCons (Tree.pack a7 certified9_7)
    (Tree.packCons (Tree.pack a8 certified9_8)
    (Tree.packCons (Tree.pack a9 certified9_9)
    (Tree.packCons (Tree.pack a10 certified9_10)
    (Tree.packCons (Tree.pack a11 certified9_11)
    (Tree.packCons (Tree.pack a12 certified9_12)
    (Tree.packCons (Tree.pack a13 certified9_13)
    (Tree.packCons (Tree.pack a14 certified9_14)
    (Tree.packCons (Tree.pack a15 certified9_15)
    (Tree.packCons (Tree.pack a16 certified9_16)
    (Tree.packCons (Tree.pack a17 certified9_17)
    (Tree.packCons (Tree.pack a18 certified9_18)
    (Tree.packCons (Tree.pack a19 certified9_19)
    (Tree.packCons (Tree.pack a20 certified9_20)
    (Tree.packCons (Tree.pack a21 certified9_21)
    (Tree.packCons (Tree.pack a22 certified9_22)
    (Tree.packCons (Tree.pack a23 certified9_23)
    (Tree.packCons (Tree.pack a24 certified9_24)
    (Tree.packCons (Tree.pack a25 certified9_25)
    (Tree.packCons (Tree.pack a26 certified9_26)
    (Tree.packCons (Tree.pack a27 certified9_27)
    (Tree.packCons (Tree.pack a28 certified9_28)
    (Tree.packCons (Tree.pack a29 certified9_29)
    (Tree.packCons (Tree.pack a30 certified9_30)
    (Tree.packCons (Tree.pack a31 certified9_31)
    (Tree.packCons (Tree.pack a32 certified9_32)
    (Tree.packCons (Tree.pack a33 certified9_33)
    (Tree.packCons (Tree.pack a34 certified9_34)
    (Tree.packCons (Tree.pack a35 certified9_35)
    (Tree.packCons (Tree.pack a36 certified9_36)
    (Tree.packCons (Tree.pack a37 certified9_37)
    (Tree.packCons (Tree.pack a38 certified9_38)
    (Tree.packCons (Tree.pack a39 certified9_39)
    (Tree.packCons (Tree.pack a40 certified9_40)
    (Tree.packCons (Tree.pack a41 certified9_41)
    (Tree.packCons (Tree.pack a42 certified9_42)
    (Tree.packCons (Tree.pack a43 certified9_43)
    (Tree.packCons (Tree.pack a44 certified9_44)
    (Tree.packCons (Tree.pack a45 certified9_45)
    (Tree.packCons (Tree.pack a46 certified9_46)
    (Tree.packCons (Tree.pack a47 certified9_47)
    (Tree.packCons (Tree.pack a48 certified9_48)
    (Tree.packCons (Tree.pack a49 certified9_49)
    (Tree.packCons (Tree.pack a50 certified9_50)
    (Tree.packCons (Tree.pack a51 certified9_51)
    (Tree.packCons (Tree.pack a52 certified9_52)
    (Tree.packCons (Tree.pack a53 certified9_53)
    (Tree.packCons (Tree.pack a54 certified9_54)
    (Tree.packCons (Tree.pack a55 certified9_55)
    (Tree.packCons (Tree.pack a56 certified9_56)
    (Tree.packCons (Tree.pack a57 certified9_57)
    (Tree.packCons (Tree.pack a58 certified9_58)
    (Tree.packCons (Tree.pack a59 certified9_59)
    (Tree.packCons (Tree.pack a60 certified9_60)
    (Tree.packCons (Tree.pack a61 certified9_61)
    (Tree.packCons (Tree.pack a62 certified9_62)
    (Tree.packCons (Tree.pack a63 certified9_63)
    (Tree.packCons (Tree.pack a64 certified9_64)
    (Tree.packCons (Tree.pack a65 certified9_65)
    (Tree.packCons (Tree.pack a66 certified9_66)
    (Tree.packCons (Tree.pack a67 certified9_67)
    (Tree.packCons (Tree.pack a68 certified9_68)
    (Tree.packCons (Tree.pack a69 certified9_69)
    (Tree.packCons (Tree.pack a70 certified9_70)
    (Tree.packCons (Tree.pack a71 certified9_71)
    (Tree.packCons (Tree.pack a72 certified9_72)
    (Tree.packCons (Tree.pack a73 certified9_73)
    (Tree.packCons (Tree.pack a74 certified9_74)
    (Tree.packCons (Tree.pack a75 certified9_75)
    (Tree.packCons (Tree.pack a76 certified9_76)
    (Tree.packCons (Tree.pack a77 certified9_77)
    (Tree.packCons (Tree.pack a78 certified9_78)
    (Tree.packCons (Tree.pack a79 certified9_79)
    (Tree.packCons (Tree.pack a80 certified9_80)
    (Tree.packCons (Tree.pack a81 certified9_81)
    (Tree.packCons (Tree.pack a82 certified9_82)
    (Tree.packCons (Tree.pack a83 certified9_83)
    (Tree.packCons (Tree.pack a84 certified9_84)
    (Tree.packCons (Tree.pack a85 certified9_85)
    (Tree.packCons (Tree.pack a86 certified9_86)
    (Tree.packCons (Tree.pack a87 certified9_87)
    (Tree.packCons (Tree.pack a88 certified9_88)
    (Tree.packCons (Tree.pack a89 certified9_89)
    (Tree.packCons (Tree.pack a90 certified9_90)
    (Tree.packCons (Tree.pack a91 certified9_91)
    (Tree.packCons (Tree.pack a92 certified9_92)
    (Tree.packCons (Tree.pack a93 certified9_93)
    (Tree.packCons (Tree.pack a94 certified9_94)
    (Tree.packCons (Tree.pack a95 certified9_95)
    (Tree.packCons (Tree.pack a96 certified9_96)
    (Tree.packCons (Tree.pack a97 certified9_97)
    (Tree.packCons (Tree.pack a98 certified9_98)
    (Tree.packCons (Tree.pack a99 certified9_99)
    (Tree.packCons (Tree.pack a100 certified9_100)
    (Tree.packCons (Tree.pack a101 certified9_101)
    (Tree.packCons (Tree.pack a102 certified9_102)
    (Tree.packCons (Tree.pack a103 certified9_103)
    (Tree.packCons (Tree.pack a104 certified9_104)
    (Tree.packCons (Tree.pack a105 certified9_105)
    (Tree.packCons (Tree.pack a106 certified9_106)
    (Tree.packCons (Tree.pack a107 certified9_107)
    (Tree.packCons (Tree.pack a108 certified9_108)
    (Tree.packCons (Tree.pack a109 certified9_109)
    (Tree.packCons (Tree.pack a110 certified9_110)
    (Tree.packCons (Tree.pack a111 certified9_111)
    (Tree.packCons (Tree.pack a112 certified9_112)
    (Tree.packCons (Tree.pack a113 certified9_113)
    (Tree.packCons (Tree.pack a114 certified9_114)
    (Tree.packCons (Tree.pack a115 certified9_115)
    (Tree.packCons (Tree.pack a116 certified9_116)
    (Tree.packCons (Tree.pack a117 certified9_117)
    (Tree.packCons (Tree.pack a118 certified9_118)
    (Tree.packCons (Tree.pack a119 certified9_119)
    (Tree.packCons (Tree.pack a120 certified9_120)
    (Tree.packCons (Tree.pack a121 certified9_121)
    (Tree.packCons (Tree.pack a122 certified9_122)
    (Tree.packCons (Tree.pack a123 certified9_123)
    (Tree.packCons (Tree.pack a124 certified9_124)
    (Tree.packCons (Tree.pack a125 certified9_125)
    (Tree.packCons (Tree.pack a126 certified9_126)
    (Tree.packCons (Tree.pack a127 certified9_127)
    (Tree.packCons (Tree.pack a128 certified9_128)
    (Tree.packCons (Tree.pack a129 certified9_129)
    (Tree.packCons (Tree.pack a130 certified9_130)
    (Tree.packCons (Tree.pack a131 certified9_131)
    (Tree.packCons (Tree.pack a132 certified9_132)
    (Tree.packCons (Tree.pack a133 certified9_133)
    (Tree.packCons (Tree.pack a134 certified9_134)
    (Tree.packCons (Tree.pack a135 certified9_135)
    Tree.packNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  apply Classical.byContradiction
  intro no
  obtain ⟨v,⟨root,pm,spin⟩,group,mg,m⟩ := at_pack t (.inl rfl) deg pos no
  have mem : (rim 9).map (stamp t ∘ v) ∈ packs9.flatten :=
    List.mem_flatten.mpr ⟨group,mg,m⟩
  exact no (hits _ mem n e f 9 t (.inl rfl) deg root pm spin rfl pos)

#print axioms nine_from_safe
end DFlat.Structure

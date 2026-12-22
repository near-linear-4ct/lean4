import TenPack9
import NineAskedPack9_0
import NineAskedPack9_1
import NineAskedPack9_2
import NineAskedPack9_3
import NineAskedPack9_4

namespace DFlat.Structure
open Plane Rules Rules.Wheel Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000

variable {n e f : Nat} {G : Plane.Rotation n e f} {x : Fin (n+1)}

theorem nine (t : G.Triangulated)
    (deg : t.graph.degree x = 9) (pos : 0 ≤ t.graph.finalCharge (phi t) x) :
    found G (t.graph.Ball x 2) :=
  nine_from_safe asked9_0 asked9_1 asked9_2 asked9_3 asked9_4 asked9_5 asked9_6 asked9_7 asked9_8 asked9_9 asked9_10 asked9_11 asked9_12 asked9_13 asked9_14 asked9_15 asked9_16 asked9_17 asked9_18 asked9_19 asked9_20 asked9_21 asked9_22 asked9_23 asked9_24 asked9_25 asked9_26 asked9_27 asked9_28 asked9_29 asked9_30 asked9_31 asked9_32 asked9_33 asked9_34 asked9_35 asked9_36 asked9_37 asked9_38 asked9_39 asked9_40 asked9_41 asked9_42 asked9_43 asked9_44 asked9_45 asked9_46 asked9_47 asked9_48 asked9_49 asked9_50 asked9_51 asked9_52 asked9_53 asked9_54 asked9_55 asked9_56 asked9_57 asked9_58 asked9_59 asked9_60 asked9_61 asked9_62 asked9_63 asked9_64 asked9_65 asked9_66 asked9_67 asked9_68 asked9_69 asked9_70 asked9_71 asked9_72 asked9_73 asked9_74 asked9_75 asked9_76 asked9_77 asked9_78 asked9_79 asked9_80 asked9_81 asked9_82 asked9_83 asked9_84 asked9_85 asked9_86 asked9_87 asked9_88 asked9_89 asked9_90 asked9_91 asked9_92 asked9_93 asked9_94 asked9_95 asked9_96 asked9_97 asked9_98 asked9_99 asked9_100 asked9_101 asked9_102 asked9_103 asked9_104 asked9_105 asked9_106 asked9_107 asked9_108 asked9_109 asked9_110 asked9_111 asked9_112 asked9_113 asked9_114 asked9_115 asked9_116 asked9_117 asked9_118 asked9_119 asked9_120 asked9_121 asked9_122 asked9_123 asked9_124 asked9_125 asked9_126 asked9_127 asked9_128 asked9_129 asked9_130 asked9_131 asked9_132 asked9_133 asked9_134 asked9_135 t deg pos

#print axioms nine
end DFlat.Structure

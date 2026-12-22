import ReverseStar
import AdjProbeRows11
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders704_1127 : Rules.Star.Rows := [[5, 6, 7, 20, 21, 23], [1, 24, 23, 21, 16, 18, 17], [9, 10, 11, 18, 15, 21], [1, 15, 18, 19, 22], [11, 12, 19, 17, 15, 16], [12, 13, 22, 17, 18], [7, 8, 9, 21, 14], [9, 16, 15, 23, 14, 20], [0, 1, 17, 19, 13], [3, 4, 5, 14, 21, 15, 24], [1, 2, 3, 23, 15]]
theorem checkedRing704_1127 : ReverseStar.ringCheck adjRow704 orders704_1127 = true := by decide +kernel
noncomputable def orders705_1128 : Rules.Star.Rows := [[7, 8, 9, 15, 16], [9, 10, 17, 16, 14], [7, 14, 15, 17, 19, 18], [10, 11, 23, 22, 19, 16, 15], [5, 6, 7, 16, 19, 20], [2, 21, 20, 18, 16, 17, 22], [4, 5, 18, 19, 21], [2, 3, 4, 20, 19], [1, 2, 19, 17, 23, 24], [11, 12, 13, 24, 22, 17], [0, 1, 22, 23, 13]]
theorem checkedRing705_1128 : ReverseStar.ringCheck adjRow705 orders705_1128 = true := by decide +kernel
noncomputable def orders706_1129 : Rules.Star.Rows := [[7, 8, 9, 23, 19, 18], [11, 12, 13, 24, 16, 22, 17], [1, 2, 22, 15, 24], [3, 20, 19, 23, 11, 15, 22], [5, 6, 7, 14, 19, 21], [14, 23, 17, 20, 21, 18], [3, 4, 21, 19, 17], [4, 5, 18, 19, 20], [2, 3, 17, 15, 16], [9, 10, 11, 17, 19, 14], [0, 1, 16, 15, 13]]
theorem checkedRing706_1129 : ReverseStar.ringCheck adjRow706 orders706_1129 = true := by decide +kernel
noncomputable def orders707_1130 : Rules.Star.Rows := [[9, 10, 23, 18, 21], [2, 3, 17, 19, 16], [1, 2, 15, 19, 24], [3, 20, 18, 23, 11, 19, 15], [14, 23, 17, 20, 22, 21], [11, 12, 13, 24, 16, 15, 17], [3, 4, 5, 22, 18, 17], [7, 8, 9, 14, 18, 22], [5, 6, 7, 21, 18, 20], [10, 11, 17, 18, 14], [0, 1, 16, 19, 13]]
theorem checkedRing707_1130 : ReverseStar.ringCheck adjRow707 orders707_1130 = true := by decide +kernel
noncomputable def orders708_1131 : Rules.Star.Rows := [[12, 13, 23, 24, 21, 20, 15], [12, 14, 20, 22, 17, 18, 16], [10, 11, 12, 15, 18, 19], [5, 6, 7, 18, 15, 22], [7, 8, 19, 16, 15, 17], [8, 9, 10, 16, 18], [4, 22, 15, 14, 21], [2, 3, 4, 20, 14, 24], [4, 5, 17, 15, 20], [0, 1, 24, 14, 13], [1, 2, 21, 14, 23]]
theorem checkedRing708_1131 : ReverseStar.ringCheck adjRow708 orders708_1131 = true := by decide +kernel
noncomputable def orders709_1132 : Rules.Star.Rows := [[9, 15, 16, 18, 17], [7, 22, 16, 14, 9, 8], [3, 18, 14, 15, 22, 23, 4], [9, 14, 18, 19, 11, 10], [2, 20, 19, 17, 14, 16, 3], [11, 17, 18, 20, 21], [1, 24, 21, 19, 18, 2], [11, 19, 20, 24, 13, 12], [6, 23, 16, 15, 7], [4, 16, 22, 6, 5], [0, 13, 21, 20, 1]]
theorem checkedRing709_1132 : ReverseStar.ringCheck adjRow709 orders709_1132 = true := by decide +kernel
noncomputable def orders710_1133 : Rules.Star.Rows := [[4, 5, 19, 15, 22, 21], [11, 12, 22, 14, 19, 18, 20], [5, 6, 7, 17, 18, 19], [7, 8, 9, 18, 16], [9, 20, 15, 19, 16, 17], [5, 16, 18, 15, 14], [9, 10, 11, 15, 18], [2, 3, 4, 14, 22, 24], [12, 13, 23, 24, 21, 14, 15], [0, 1, 24, 22, 13], [1, 2, 21, 22, 23]]
theorem checkedRing710_1133 : ReverseStar.ringCheck adjRow710 orders710_1133 = true := by decide +kernel
noncomputable def orders711_1134 : Rules.Star.Rows := [[9, 10, 11, 18, 15, 16], [5, 6, 17, 16, 14, 18, 21], [8, 9, 14, 15, 17], [6, 7, 8, 16, 15], [11, 12, 13, 21, 15, 14], [3, 4, 5, 21, 20, 22], [19, 21, 23, 24, 22], [5, 15, 18, 13, 23, 20, 19], [2, 3, 19, 20, 24], [0, 1, 24, 20, 21, 13], [1, 2, 22, 20, 23]]
theorem checkedRing711_1134 : ReverseStar.ringCheck adjRow711 orders711_1134 = true := by decide +kernel
noncomputable def orders712_1135 : Rules.Star.Rows := [[5, 17, 20, 13, 24, 23, 21], [3, 4, 21, 23, 22], [9, 10, 11, 20, 17, 18], [5, 6, 19, 18, 16, 20, 14], [8, 9, 16, 17, 19], [6, 7, 8, 18, 17], [11, 12, 13, 14, 17, 16], [4, 5, 14, 23, 15], [1, 2, 3, 15, 23, 24], [14, 24, 22, 15, 21], [0, 1, 22, 23, 14, 13]]
theorem checkedRing712_1135 : ReverseStar.ringCheck adjRow712 orders712_1135 = true := by decide +kernel
noncomputable def orders713_1136 : Rules.Star.Rows := [[1, 15, 20, 22, 8, 18, 24], [1, 2, 3, 19, 23, 20, 14], [6, 7, 22, 20, 23], [9, 10, 11, 21, 18], [8, 9, 17, 21, 24, 14], [3, 4, 5, 23, 15], [14, 15, 23, 16, 22], [11, 12, 13, 24, 18, 17], [7, 8, 14, 20, 16], [5, 6, 16, 20, 15, 19], [0, 1, 14, 18, 21, 13]]
theorem checkedRing713_1136 : ReverseStar.ringCheck adjRow713 orders713_1136 = true := by decide +kernel
noncomputable def orders714_1137 : Rules.Star.Rows := [[9, 16, 20, 17, 23], [11, 12, 13, 24, 22, 21], [9, 10, 11, 21, 20, 14], [4, 5, 19, 23, 14, 20, 18], [2, 3, 4, 17, 20], [5, 6, 7, 23, 17], [2, 18, 17, 14, 16, 21, 22], [11, 15, 22, 20, 16], [1, 2, 20, 21, 15, 24], [7, 8, 9, 14, 17, 19], [0, 1, 22, 15, 13]]
theorem checkedRing714_1137 : ReverseStar.ringCheck adjRow714 orders714_1137 = true := by decide +kernel
noncomputable def orders715_1138 : Rules.Star.Rows := [[11, 12, 13, 16, 17, 19], [6, 7, 20, 21, 23], [0, 1, 24, 17, 14, 13], [8, 9, 19, 14, 16, 24, 22], [2, 3, 4, 23, 21, 22], [9, 10, 11, 14, 17], [7, 8, 22, 21, 15], [15, 20, 22, 18, 23], [2, 18, 21, 20, 8, 17, 24], [4, 5, 6, 15, 21, 18], [1, 2, 22, 17, 16]]
theorem checkedRing715_1138 : ReverseStar.ringCheck adjRow715 orders715_1138 = true := by decide +kernel
noncomputable def orders716_1139 : Rules.Star.Rows := [[0, 1, 24, 20, 14], [5, 6, 23, 24, 22, 21], [11, 12, 20, 24, 23], [10, 11, 23, 19, 25], [6, 7, 8, 25, 18, 23], [12, 13, 14, 15, 24, 17], [3, 4, 5, 16, 22], [1, 2, 3, 21, 16, 24], [6, 19, 18, 11, 17, 24, 16], [1, 22, 16, 23, 17, 20, 15], [8, 9, 10, 18, 19]]
theorem checkedRing716_1139 : ReverseStar.ringCheck adjRow716 orders716_1139 = true := by decide +kernel
noncomputable def orders717_1140 : Rules.Star.Rows := [[0, 1, 25, 19, 23, 14], [2, 20, 17, 18, 10, 19, 25], [6, 22, 18, 16, 20, 24], [8, 9, 10, 16, 17, 22], [10, 11, 21, 23, 15, 25, 16], [2, 3, 4, 24, 17, 16], [11, 12, 13, 23, 19], [6, 7, 8, 18, 17], [13, 14, 15, 19, 21], [4, 5, 6, 17, 20], [1, 2, 16, 19, 15]]
theorem checkedRing717_1140 : ReverseStar.ringCheck adjRow717 orders717_1140 = true := by decide +kernel
noncomputable def orders718_1141 : Rules.Star.Rows := [[0, 1, 15, 22, 13], [1, 25, 23, 22, 14], [2, 3, 4, 20, 23, 25], [9, 10, 11, 20, 18, 24], [4, 21, 19, 24, 17, 20], [6, 7, 8, 24, 18, 21], [4, 18, 17, 11, 22, 23, 16], [4, 5, 6, 19, 18], [11, 12, 13, 14, 15, 23, 20], [15, 25, 16, 20, 22], [8, 9, 17, 18, 19], [1, 2, 16, 23, 15]]
theorem checkedRing718_1141 : ReverseStar.ringCheck adjRow718 orders718_1141 = true := by decide +kernel
noncomputable def orders719_1142 : Rules.Star.Rows := [[9, 10, 21, 18, 15], [9, 14, 18, 20, 19], [5, 6, 7, 19, 20], [4, 20, 18, 21, 12, 22, 23], [14, 21, 17, 20, 15], [7, 8, 9, 15, 20, 16], [4, 5, 16, 19, 15, 18, 17], [10, 11, 12, 17, 18, 14], [12, 13, 25, 24, 23, 17], [2, 3, 4, 17, 22, 24], [1, 2, 23, 22, 25], [0, 1, 24, 22, 13]]
theorem checkedRing719_1142 : ReverseStar.ringCheck adjRow719 orders719_1142 = true := by decide +kernel
noncomputable def orders720_1143 : Rules.Star.Rows := [[6, 17, 15, 16, 13, 20, 22], [14, 17, 18, 19, 16], [12, 13, 14, 15, 19], [6, 7, 8, 21, 18, 15, 14], [10, 11, 19, 15, 17, 21], [11, 12, 16, 15, 18], [13, 25, 23, 24, 22, 14], [8, 9, 10, 18, 17], [4, 5, 6, 14, 20, 24], [1, 2, 3, 24, 20, 25], [3, 4, 22, 20, 23], [0, 1, 23, 20, 13]]
theorem checkedRing720_1143 : ReverseStar.ringCheck adjRow720 orders720_1143 = true := by decide +kernel
noncomputable def orders721_1144 : Rules.Star.Rows := [[20, 22, 23, 25, 24], [7, 17, 18, 19, 8], [9, 19, 18, 20, 11, 10], [5, 21, 18, 15, 7, 6], [3, 20, 16, 19, 15, 17, 21], [8, 15, 18, 16, 9], [3, 22, 14, 24, 11, 16, 18], [3, 18, 17, 5, 4], [1, 23, 14, 20, 3, 2], [0, 13, 25, 14, 22, 1], [11, 20, 14, 25, 12], [12, 24, 14, 23, 13]]
theorem checkedRing721_1144 : ReverseStar.ringCheck adjRow721 orders721_1144 = true := by decide +kernel
noncomputable def orders722_1145 : Rules.Star.Rows := [[5, 17, 18, 15, 16, 19, 20], [10, 16, 14, 18, 11], [9, 19, 14, 15, 10], [5, 22, 21, 23, 13, 18, 14], [11, 15, 14, 17, 13, 12], [7, 20, 14, 16, 9, 8], [5, 14, 19, 7, 6], [17, 22, 24, 25, 23], [3, 24, 21, 17, 5, 4], [0, 13, 17, 21, 25, 1], [2, 25, 21, 22, 3], [1, 23, 21, 24, 2]]
theorem checkedRing722_1145 : ReverseStar.ringCheck adjRow722 orders722_1145 = true := by decide +kernel
noncomputable def orders723_1146 : Rules.Star.Rows := [[7, 8, 21, 19, 18, 20], [11, 12, 13, 22, 19, 16], [10, 11, 15, 19, 21], [1, 2, 3, 18, 19, 22], [3, 4, 5, 20, 14, 19, 17], [14, 21, 16, 15, 22, 17, 18], [5, 6, 7, 14, 18], [8, 9, 10, 16, 19, 14], [0, 1, 17, 19, 15, 13]]
theorem checkedRing723_1146 : ReverseStar.ringCheck adjRow723 orders723_1146 = true := by decide +kernel
noncomputable def orders724_1147 : Rules.Star.Rows := [[3, 4, 5, 15, 17, 16, 20], [5, 6, 7, 21, 17, 14], [12, 13, 22, 20, 14, 17, 19], [14, 15, 21, 18, 19, 16], [9, 10, 11, 19, 17, 21], [11, 12, 16, 17, 18], [1, 2, 3, 14, 16, 22], [7, 8, 9, 18, 17, 15], [0, 1, 20, 16, 13]]
theorem checkedRing724_1147 : ReverseStar.ringCheck adjRow724 orders724_1147 = true := by decide +kernel
noncomputable def orders725_1148 : Rules.Star.Rows := [[11, 14, 15, 17, 16], [11, 12, 22, 19, 15, 13], [13, 14, 19, 18, 17], [9, 10, 11, 13, 17], [7, 8, 9, 16, 13, 15, 18], [5, 6, 7, 17, 15, 19, 21], [14, 22, 20, 21, 18, 15], [1, 2, 3, 21, 19, 22], [3, 4, 5, 18, 19, 20], [0, 1, 20, 19, 14, 12]]
theorem checkedRing725_1148 : ReverseStar.ringCheck adjRow725 orders725_1148 = true := by decide +kernel
noncomputable def orders726_1149 : Rules.Star.Rows := [[8, 9, 10, 21, 17, 16, 20], [2, 3, 4, 19, 16, 18], [1, 2, 18, 17, 21, 22], [13, 17, 18, 14, 19, 20], [13, 21, 15, 18, 16], [2, 14, 16, 17, 15], [4, 5, 6, 20, 16, 14], [6, 7, 8, 13, 16, 19], [10, 11, 12, 22, 15, 17, 13], [0, 1, 15, 21, 12]]
theorem checkedRing726_1149 : ReverseStar.ringCheck adjRow726 orders726_1149 = true := by decide +kernel
noncomputable def orders727_1150 : Rules.Star.Rows := [[5, 6, 19, 20, 21, 18], [15, 17, 16, 22, 20, 19], [7, 8, 17, 14, 19], [10, 11, 12, 22, 14, 17], [8, 9, 10, 16, 14, 15], [3, 4, 5, 13, 21], [6, 7, 15, 14, 20, 13], [13, 19, 14, 22, 21], [1, 2, 3, 18, 13, 20, 22], [0, 1, 21, 20, 14, 16, 12]]
theorem checkedRing727_1150 : ReverseStar.ringCheck adjRow727 orders727_1150 = true := by decide +kernel
noncomputable def orders728_1151 : Rules.Star.Rows := [[10, 11, 16, 14, 17], [13, 16, 19, 15, 17], [5, 6, 18, 17, 14, 19, 21], [11, 12, 22, 19, 14, 13], [8, 9, 10, 13, 14, 15, 18], [6, 7, 8, 17, 15], [14, 16, 22, 20, 21, 15], [1, 2, 3, 21, 19, 22], [3, 4, 5, 15, 19, 20], [0, 1, 20, 19, 16, 12]]
theorem checkedRing728_1151 : ReverseStar.ringCheck adjRow728 orders728_1151 = true := by decide +kernel
noncomputable def orders729_1152 : Rules.Star.Rows := [[3, 16, 15, 22, 20, 21], [5, 6, 22, 14, 16], [3, 4, 5, 15, 14], [11, 12, 13, 23, 20, 18], [9, 10, 11, 17, 20, 19], [8, 9, 18, 20, 22], [14, 22, 19, 18, 17, 23, 21], [1, 2, 3, 14, 20, 23], [6, 7, 8, 19, 20, 14, 15], [0, 1, 21, 20, 17, 13]]
theorem checkedRing729_1152 : ReverseStar.ringCheck adjRow729 orders729_1152 = true := by decide +kernel
noncomputable def orders730_1153 : Rules.Star.Rows := [[9, 10, 11, 18, 20, 15, 22], [14, 20, 23, 19, 21, 22], [1, 2, 20, 18, 17], [0, 1, 16, 18, 13], [11, 12, 13, 17, 16, 20, 14], [4, 5, 6, 21, 15, 23], [2, 23, 15, 14, 18, 16], [6, 7, 8, 22, 15, 19], [8, 9, 14, 15, 21], [2, 3, 4, 19, 15, 20]]
theorem checkedRing730_1153 : ReverseStar.ringCheck adjRow730 orders730_1153 = true := by decide +kernel
noncomputable def orders731_1154 : Rules.Star.Rows := [[11, 12, 13, 19, 18, 16], [5, 22, 16, 18, 17], [10, 11, 14, 18, 15, 22, 20], [3, 4, 5, 15, 18, 21], [14, 19, 21, 17, 15, 16], [0, 1, 21, 18, 14, 13], [9, 10, 16, 22, 23], [1, 2, 3, 17, 18, 19], [5, 6, 7, 23, 20, 16, 15], [7, 8, 9, 20, 22]]
theorem checkedRing731_1154 : ReverseStar.ringCheck adjRow731 orders731_1154 = true := by decide +kernel
noncomputable def orders732_1155 : Rules.Star.Rows := [[9, 10, 11, 19, 21, 16, 20], [5, 6, 7, 20, 16, 18], [14, 21, 17, 18, 15, 20], [3, 4, 18, 16, 21, 22], [4, 5, 15, 16, 17], [11, 12, 13, 23, 21, 14], [7, 8, 9, 14, 16, 15], [1, 22, 17, 16, 14, 19, 23], [1, 2, 3, 17, 21], [0, 1, 21, 19, 13]]
theorem checkedRing732_1155 : ReverseStar.ringCheck adjRow732 orders732_1155 = true := by decide +kernel
noncomputable def orders733_1156 : Rules.Star.Rows := [[1, 2, 19, 20, 16, 23], [7, 8, 21, 16, 22], [14, 20, 22, 15, 21, 18, 23], [10, 11, 12, 18, 21], [12, 13, 23, 16, 21, 17], [2, 3, 4, 20, 14], [4, 5, 22, 16, 14, 19], [8, 9, 10, 17, 18, 16, 15], [5, 6, 7, 15, 16, 20], [0, 1, 14, 16, 18, 13]]
theorem checkedRing733_1156 : ReverseStar.ringCheck adjRow733 orders733_1156 = true := by decide +kernel
noncomputable def orders734_1157 : Rules.Star.Rows := [[6, 7, 18, 19, 15], [4, 5, 6, 14, 19, 16, 20], [11, 22, 21, 20, 15, 19, 17], [9, 10, 11, 16, 19, 18], [7, 8, 9, 17, 19, 14], [14, 18, 17, 16, 15], [2, 3, 4, 15, 16, 21], [1, 2, 20, 16, 22, 23], [11, 12, 13, 23, 21, 16], [0, 1, 21, 22, 13]]
theorem checkedRing734_1157 : ReverseStar.ringCheck adjRow734 orders734_1157 = true := by decide +kernel
noncomputable def orders735_1158 : Rules.Star.Rows := [[10, 11, 22, 21, 20, 16, 19], [7, 8, 19, 16, 17], [14, 20, 18, 17, 15, 19], [5, 6, 7, 15, 16, 18], [4, 5, 17, 16, 20], [8, 9, 10, 14, 16, 15], [2, 3, 4, 18, 16, 14, 21], [1, 2, 20, 14, 22, 23], [11, 12, 13, 23, 21, 14], [0, 1, 21, 22, 13]]
theorem checkedRing735_1158 : ReverseStar.ringCheck adjRow735 orders735_1158 = true := by decide +kernel
noncomputable def orders736_1159 : Rules.Star.Rows := [[1, 17, 16, 21, 19, 23], [3, 4, 5, 22, 16, 18], [14, 17, 18, 15, 22, 20, 21], [1, 2, 18, 16, 14], [2, 3, 15, 16, 17], [11, 12, 13, 23, 14, 21], [7, 8, 9, 21, 16, 22], [9, 10, 11, 19, 14, 16, 20], [5, 6, 7, 20, 16, 15], [0, 1, 14, 19, 13]]
theorem checkedRing736_1159 : ReverseStar.ringCheck adjRow736 orders736_1159 = true := by decide +kernel
noncomputable def orders737_1160 : Rules.Star.Rows := [[3, 4, 5, 18, 19, 16, 15], [1, 2, 3, 14, 16, 22], [14, 19, 20, 23, 21, 22, 15], [7, 8, 9, 19, 18], [5, 6, 7, 17, 19, 14], [9, 20, 16, 14, 18, 17], [9, 10, 11, 23, 16, 19], [12, 13, 22, 16, 23], [0, 1, 15, 16, 21, 13], [11, 12, 21, 16, 20]]
theorem checkedRing737_1160 : ReverseStar.ringCheck adjRow737 orders737_1160 = true := by decide +kernel
noncomputable def orders738_1161 : Rules.Star.Rows := [[5, 6, 15, 21, 22], [6, 7, 20, 21, 14], [11, 12, 13, 19, 18, 17], [9, 10, 11, 16, 18, 21, 20], [1, 23, 21, 17, 16, 19], [0, 1, 18, 16, 13], [7, 8, 9, 17, 21, 15], [14, 15, 20, 17, 18, 23, 22], [3, 4, 5, 14, 21, 23], [1, 2, 3, 22, 21, 18]]
theorem checkedRing738_1161 : ReverseStar.ringCheck adjRow738 orders738_1161 = true := by decide +kernel
noncomputable def orders740_1162 : Rules.Star.Rows := [[8, 9, 16, 17, 15], [6, 7, 8, 14, 17, 22], [9, 10, 11, 20, 17, 14], [14, 16, 20, 21, 22, 15], [0, 1, 23, 20, 19, 13], [11, 12, 13, 18, 20], [11, 19, 18, 23, 21, 17, 16], [2, 3, 4, 22, 17, 20, 23], [4, 5, 6, 15, 17, 21], [1, 2, 21, 20, 18]]
theorem checkedRing740_1162 : ReverseStar.ringCheck adjRow740 orders740_1162 = true := by decide +kernel
noncomputable def orders741_1163 : Rules.Star.Rows := [[7, 8, 17, 15, 16, 19, 18], [10, 11, 12, 16, 14, 17], [12, 13, 23, 19, 14, 15], [8, 9, 10, 15, 14], [6, 7, 14, 19, 20], [14, 16, 23, 21, 22, 20, 18], [4, 5, 6, 18, 19, 22], [1, 2, 3, 22, 19, 23], [3, 4, 20, 19, 21], [0, 1, 21, 19, 16, 13]]
theorem checkedRing741_1163 : ReverseStar.ringCheck adjRow741 orders741_1163 = true := by decide +kernel
noncomputable def orders742_1164 : Rules.Star.Rows := [[11, 12, 16, 15, 18], [14, 16, 17, 19, 20, 18], [12, 13, 17, 15, 14], [13, 23, 21, 22, 19, 15, 16], [9, 10, 11, 14, 15, 20], [5, 6, 7, 20, 15, 17, 22], [7, 8, 9, 18, 15, 19], [1, 2, 3, 22, 17, 23], [3, 4, 5, 19, 17, 21], [0, 1, 21, 17, 13]]
theorem checkedRing742_1164 : ReverseStar.ringCheck adjRow742 orders742_1164 = true := by decide +kernel
noncomputable def orders743_1165 : Rules.Star.Rows := [[9, 10, 17, 16, 19, 18], [12, 13, 19, 15, 17], [10, 11, 12, 16, 15], [7, 8, 9, 15, 19, 21], [13, 14, 24, 21, 18, 15, 16], [5, 6, 7, 21, 23], [7, 18, 19, 24, 22, 23, 20], [1, 2, 3, 23, 21, 24], [3, 4, 5, 20, 21, 22], [0, 1, 22, 21, 19, 14]]
theorem checkedRing743_1165 : ReverseStar.ringCheck adjRow743 orders743_1165 = true := by decide +kernel
noncomputable def orders744_1166 : Rules.Star.Rows := [[7, 8, 22, 19, 18], [12, 13, 14, 24, 20, 21], [2, 3, 19, 22, 23, 21, 20], [5, 6, 7, 15, 19], [3, 4, 5, 18, 15, 22, 17], [1, 2, 17, 21, 16, 24], [11, 12, 16, 20, 17, 23], [8, 9, 23, 17, 19, 15], [9, 10, 11, 21, 17, 22], [0, 1, 20, 16, 14]]
theorem checkedRing744_1166 : ReverseStar.ringCheck adjRow744 orders744_1166 = true := by decide +kernel
noncomputable def orders745_1167 : Rules.Star.Rows := [[4, 5, 6, 22, 19], [9, 10, 21, 20, 18, 19, 23], [12, 13, 14, 24, 20, 21], [1, 2, 3, 19, 16, 20], [3, 4, 15, 22, 23, 16, 18], [1, 18, 16, 21, 17, 24], [10, 11, 12, 17, 20, 16], [6, 7, 23, 19, 15], [7, 8, 9, 16, 19, 22], [0, 1, 20, 17, 14]]
theorem checkedRing745_1167 : ReverseStar.ringCheck adjRow745 orders745_1167 = true := by decide +kernel
noncomputable def orders746_1168 : Rules.Star.Rows := [[7, 8, 22, 23, 17, 16], [5, 6, 7, 15, 17, 18], [2, 3, 18, 16, 15, 23], [3, 4, 5, 16, 17], [12, 13, 14, 24, 21, 23, 20], [10, 11, 12, 19, 23, 22], [1, 2, 23, 19, 24], [8, 9, 10, 20, 23, 15], [2, 17, 15, 22, 20, 19, 21], [0, 1, 21, 19, 14]]
theorem checkedRing746_1168 : ReverseStar.ringCheck adjRow746 orders746_1168 = true := by decide +kernel
noncomputable def orders747_1169 : Rules.Star.Rows := [[8, 9, 10, 23, 17], [4, 5, 6, 17, 23, 22], [6, 7, 8, 15, 23, 16], [11, 12, 21, 19, 20, 22, 23], [1, 2, 20, 18, 21, 24], [2, 3, 4, 22, 18, 19], [12, 13, 14, 24, 19, 18], [4, 16, 23, 18, 20], [10, 11, 18, 22, 16, 17, 15], [0, 1, 19, 21, 14]]
theorem checkedRing747_1169 : ReverseStar.ringCheck adjRow747 orders747_1169 = true := by decide +kernel
noncomputable def orders748_1170 : Rules.Star.Rows := [[7, 8, 23, 18, 19, 20], [1, 2, 18, 17, 24], [10, 21, 22, 24, 16, 18, 23], [2, 3, 19, 15, 23, 17, 16], [3, 4, 5, 20, 15, 18], [5, 6, 7, 15, 19], [10, 11, 12, 22, 17], [12, 13, 14, 24, 17, 21], [8, 9, 10, 17, 18, 15], [0, 1, 16, 17, 22, 14]]
theorem checkedRing748_1170 : ReverseStar.ringCheck adjRow748 orders748_1170 = true := by decide +kernel
noncomputable def orders749_1171 : Rules.Star.Rows := [[11, 17, 22, 19, 20, 23, 21], [1, 24, 18, 21, 23, 2], [9, 22, 15, 11, 10], [12, 21, 16, 24, 14, 13], [5, 20, 15, 22, 7, 6], [4, 23, 15, 19, 5], [11, 15, 23, 16, 18, 12], [7, 19, 15, 17, 9, 8], [2, 16, 21, 15, 20, 4, 3], [0, 14, 18, 16, 1]]
theorem checkedRing749_1171 : ReverseStar.ringCheck adjRow749 orders749_1171 = true := by decide +kernel
noncomputable def orders750_1172 : Rules.Star.Rows := [[1, 2, 3, 20, 19, 23], [6, 7, 8, 24, 18, 21], [12, 13, 19, 21, 18, 22], [10, 22, 17, 21, 16, 24], [13, 14, 23, 15, 20, 21, 17], [3, 4, 5, 21, 19, 15], [5, 6, 16, 18, 17, 19, 20], [10, 11, 12, 17, 18], [0, 1, 15, 19, 14], [8, 9, 10, 18, 16]]
theorem checkedRing750_1172 : ReverseStar.ringCheck adjRow750 orders750_1172 = true := by decide +kernel
noncomputable def orders751_1173 : Rules.Star.Rows := [[11, 12, 17, 18, 21, 19, 20], [7, 8, 9, 20, 19, 23], [12, 13, 14, 24, 18, 15], [3, 21, 15, 17, 24, 22], [4, 5, 23, 16, 20, 15, 21], [9, 10, 11, 15, 19, 16], [3, 4, 19, 15, 18], [1, 2, 3, 18, 24], [5, 6, 7, 16, 19], [0, 1, 22, 18, 17, 14]]
theorem checkedRing751_1173 : ReverseStar.ringCheck adjRow751 orders751_1173 = true := by decide +kernel
noncomputable def orders752_1174 : Rules.Star.Rows := [[14, 20, 18, 22, 21], [10, 20, 13, 21, 15], [8, 9, 10, 14, 21, 16], [6, 7, 8, 15, 21], [1, 2, 3, 22, 18, 23], [13, 20, 19, 23, 17, 22], [10, 11, 12, 23, 18, 20], [10, 19, 18, 13, 14], [5, 6, 16, 15, 14, 13, 22], [3, 4, 5, 21, 13, 18, 17], [0, 1, 17, 18, 19, 12]]
theorem checkedRing752_1174 : ReverseStar.ringCheck adjRow752 orders752_1174 = true := by decide +kernel
noncomputable def orders753_1175 : Rules.Star.Rows := [[10, 11, 12, 21, 16, 15], [8, 9, 10, 14, 16, 18], [14, 21, 23, 22, 17, 18, 15], [3, 19, 18, 16, 22], [7, 8, 15, 16, 17, 19, 20], [3, 4, 5, 20, 18, 17], [5, 6, 7, 18, 19], [12, 13, 24, 23, 16, 14], [1, 2, 3, 17, 16, 23], [1, 22, 16, 21, 24], [0, 1, 23, 21, 13]]
theorem checkedRing753_1175 : ReverseStar.ringCheck adjRow753 orders753_1175 = true := by decide +kernel
noncomputable def orders754_1176 : Rules.Star.Rows := [[5, 6, 15, 16, 18, 17, 19], [6, 7, 8, 16, 14], [8, 9, 18, 14, 15], [11, 23, 21, 19, 14, 18], [9, 10, 11, 17, 14, 16], [3, 4, 5, 14, 17, 21, 20], [1, 2, 3, 19, 21, 24], [17, 23, 22, 24, 20, 19], [12, 13, 24, 21, 23], [11, 12, 22, 21, 17], [0, 1, 20, 21, 22, 13]]
theorem checkedRing754_1176 : ReverseStar.ringCheck adjRow754 orders754_1176 = true := by decide +kernel
noncomputable def orders755_1177 : Rules.Star.Rows := [[4, 5, 6, 16, 20, 18], [10, 11, 12, 22, 18, 20, 19], [6, 7, 17, 20, 14], [7, 8, 19, 20, 16], [4, 14, 20, 15, 22, 21], [8, 9, 10, 15, 20, 17], [14, 16, 17, 19, 15, 18], [2, 3, 4, 18, 22, 23], [12, 13, 24, 23, 21, 18, 15], [1, 2, 21, 22, 24], [0, 1, 23, 22, 13]]
theorem checkedRing755_1177 : ReverseStar.ringCheck adjRow755 orders755_1177 = true := by decide +kernel
noncomputable def orders756_1178 : Rules.Star.Rows := [[8, 9, 20, 19, 16], [10, 11, 12, 22, 18, 19, 20], [6, 7, 8, 14, 19, 17], [4, 5, 6, 16, 19, 18], [4, 17, 19, 15, 22, 21], [14, 20, 15, 18, 17, 16], [9, 10, 15, 19, 14], [2, 3, 4, 18, 22, 23], [12, 13, 24, 23, 21, 18, 15], [1, 2, 21, 22, 24], [0, 1, 23, 22, 13]]
theorem checkedRing756_1178 : ReverseStar.ringCheck adjRow756 orders756_1178 = true := by decide +kernel
noncomputable def orders757_1179 : Rules.Star.Rows := [[0, 1, 23, 17, 13], [3, 4, 5, 21, 16, 22], [9, 18, 22, 15, 21, 20], [11, 12, 13, 14, 23, 19, 18], [9, 10, 11, 17, 19, 22, 16], [17, 23, 24, 22, 18], [7, 8, 9, 16, 21], [5, 6, 7, 20, 16, 15], [3, 15, 16, 18, 19, 24], [1, 2, 24, 19, 17, 14], [2, 3, 22, 19, 23]]
theorem checkedRing757_1179 : ReverseStar.ringCheck adjRow757 orders757_1179 = true := by decide +kernel
noncomputable def orders758_1180 : Rules.Star.Rows := [[7, 8, 9, 24, 15, 20], [14, 24, 22, 23, 16, 20], [13, 17, 18, 19, 20, 15, 23], [0, 1, 18, 16, 13], [1, 2, 3, 19, 16, 17], [3, 4, 5, 21, 20, 16, 18], [7, 14, 15, 16, 19, 21], [5, 6, 7, 20, 19], [11, 12, 23, 15, 24], [12, 13, 16, 15, 22], [9, 10, 11, 22, 15, 14]]
theorem checkedRing758_1180 : ReverseStar.ringCheck adjRow758 orders758_1180 = true := by decide +kernel
noncomputable def orders759_1181 : Rules.Star.Rows := [[9, 10, 11, 15, 18, 16], [11, 12, 17, 18, 14], [7, 8, 9, 14, 18], [12, 24, 19, 20, 18, 15], [6, 7, 16, 14, 15, 17, 20], [17, 24, 23, 21, 22, 20], [4, 5, 6, 18, 17, 19, 22], [1, 2, 22, 19, 23], [2, 3, 4, 20, 19, 21], [0, 1, 21, 19, 24, 13], [12, 13, 23, 19, 17]]
theorem checkedRing759_1181 : ReverseStar.ringCheck adjRow759 orders759_1181 = true := by decide +kernel
noncomputable def orders760_1182 : Rules.Star.Rows := [[12, 13, 15, 16, 17], [13, 24, 21, 18, 16, 14], [7, 8, 19, 17, 14, 15, 18], [10, 11, 12, 14, 16, 19], [5, 6, 7, 16, 15, 21, 20], [8, 9, 10, 17, 16], [3, 4, 5, 18, 21, 22], [15, 24, 23, 22, 20, 18], [2, 3, 20, 21, 23], [1, 2, 22, 21, 24], [0, 1, 23, 21, 15, 13]]
theorem checkedRing760_1182 : ReverseStar.ringCheck adjRow760 orders760_1182 = true := by decide +kernel
noncomputable def orders761_1183 : Rules.Star.Rows := [[10, 11, 12, 24, 23, 22], [7, 8, 9, 21, 16, 19], [4, 5, 19, 15, 21, 22, 17], [2, 3, 4, 16, 22, 23, 18], [1, 2, 17, 23, 20], [5, 6, 7, 15, 16], [0, 1, 18, 23, 24, 13], [9, 10, 22, 16, 15], [10, 14, 23, 17, 16, 21], [14, 24, 20, 18, 17, 22], [12, 13, 20, 23, 14]]
theorem checkedRing761_1183 : ReverseStar.ringCheck adjRow761 orders761_1183 = true := by decide +kernel
noncomputable def orders762_1184 : Rules.Star.Rows := [[15, 16, 17, 23, 20, 19], [4, 5, 6, 16, 14, 19], [6, 7, 17, 14, 15], [7, 8, 23, 14, 16], [11, 12, 13, 22, 21], [2, 3, 4, 15, 14, 20], [2, 19, 14, 23, 21, 24], [10, 11, 18, 22, 24, 20, 23], [0, 1, 24, 21, 18, 13], [8, 9, 10, 21, 20, 14, 17], [1, 2, 20, 21, 22]]
theorem checkedRing762_1184 : ReverseStar.ringCheck adjRow762 orders762_1184 = true := by decide +kernel
noncomputable def orders763_1185 : Rules.Star.Rows := [[7, 8, 15, 22, 23], [8, 9, 16, 20, 19, 22, 14], [9, 10, 18, 20, 15], [3, 4, 5, 23, 22], [10, 11, 21, 20, 16], [1, 2, 22, 15, 20, 24], [15, 16, 18, 21, 24, 19], [11, 12, 13, 24, 20, 18], [2, 3, 17, 23, 14, 15, 19], [5, 6, 7, 14, 22, 17], [0, 1, 19, 20, 21, 13]]
theorem checkedRing763_1185 : ReverseStar.ringCheck adjRow763 orders763_1185 = true := by decide +kernel
noncomputable def orders764_1186 : Rules.Star.Rows := [[4, 5, 6, 17, 20], [11, 23, 19, 20, 17, 16], [9, 10, 11, 15, 17, 18], [6, 7, 18, 16, 15, 20, 14], [7, 8, 9, 16, 17], [15, 23, 24, 22, 21, 20], [3, 4, 14, 17, 15, 19, 21], [1, 2, 3, 20, 19, 22], [0, 1, 21, 19, 24, 13], [11, 12, 24, 19, 15], [12, 13, 22, 19, 23]]
theorem checkedRing764_1186 : ReverseStar.ringCheck adjRow764 orders764_1186 = true := by decide +kernel
noncomputable def orders765_1187 : Rules.Star.Rows := [[3, 4, 5, 18, 16, 19], [9, 10, 23, 21, 19, 16, 20], [14, 18, 17, 20, 15, 19], [6, 7, 20, 16, 18], [5, 6, 17, 16, 14], [3, 14, 16, 15, 21, 22], [7, 8, 9, 15, 16, 17], [12, 13, 24, 22, 19, 15, 23], [1, 2, 3, 19, 21, 24], [10, 11, 12, 21, 15], [0, 1, 22, 21, 13]]
theorem checkedRing765_1187 : ReverseStar.ringCheck adjRow765 orders765_1187 = true := by decide +kernel
noncomputable def orders766_1188 : Rules.Star.Rows := [[12, 24, 19, 17, 25], [0, 1, 20, 19, 24, 14], [8, 9, 10, 25, 15, 19], [5, 6, 7, 22, 23], [8, 17, 15, 24, 16, 20, 22], [1, 2, 21, 22, 19, 16], [2, 3, 23, 22, 20], [7, 8, 19, 20, 21, 23, 18], [3, 4, 5, 18, 22, 21], [12, 13, 14, 16, 19, 15], [10, 11, 12, 15, 17]]
theorem checkedRing766_1188 : ReverseStar.ringCheck adjRow766 orders766_1188 = true := by decide +kernel
noncomputable def orders767_1189 : Rules.Star.Rows := [[5, 6, 7, 23, 21, 16, 17], [14, 18, 17, 15, 21, 20, 19], [4, 5, 15, 16, 18, 22], [14, 25, 24, 22, 17, 16], [12, 13, 14, 16, 20], [10, 11, 12, 19, 16, 21], [9, 10, 20, 16, 15, 23], [2, 3, 4, 17, 18, 24], [7, 8, 9, 21, 15], [1, 2, 22, 18, 25], [0, 1, 24, 18, 14]]
theorem checkedRing767_1189 : ReverseStar.ringCheck adjRow767 orders767_1189 = true := by decide +kernel
end DFlat.Cartwheel.Cover

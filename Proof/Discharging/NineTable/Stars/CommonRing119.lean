import ReverseStar
import AdjProbeRows119
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders7616_1064 : Rules.Star.Rows := [[10, 11, 21, 15, 14, 18, 19], [3, 4, 5, 20, 18, 13, 15, 16, 17], [13, 21, 22, 16, 14], [1, 17, 14, 15, 22], [1, 2, 3, 14, 16], [7, 8, 19, 13, 14, 20], [8, 9, 10, 13, 18], [5, 6, 7, 18, 14], [0, 22, 15, 13, 11, 12], [0, 1, 16, 15, 21]]
theorem checkedRing7616_1064 : ReverseStar.ringCheck adjRow7616 orders7616_1064 = true := by decide +kernel
noncomputable def orders7617_1065 : Rules.Star.Rows := [[1, 2, 3, 19, 14, 15, 16], [9, 10, 18, 15, 13, 19, 20, 21, 22], [13, 14, 18, 17, 16], [0, 1, 13, 15, 17], [0, 16, 15, 18, 12], [10, 11, 12, 17, 15, 14], [3, 4, 20, 14, 13], [4, 5, 6, 21, 14, 19], [6, 7, 22, 14, 20], [7, 8, 9, 14, 21]]
theorem checkedRing7617_1065 : ReverseStar.ringCheck adjRow7617 orders7617_1065 = true := by decide +kernel
noncomputable def orders7618_1066 : Rules.Star.Rows := [[1, 2, 3, 17, 18, 19, 14, 15, 16], [13, 19, 22, 20, 15], [12, 16, 13, 14, 20], [0, 1, 13, 15, 12], [3, 4, 5, 21, 18, 13], [7, 19, 13, 17, 21], [7, 8, 9, 22, 14, 13, 18], [11, 12, 15, 14, 22], [5, 6, 7, 18, 17], [9, 10, 11, 20, 14, 19]]
theorem checkedRing7618_1066 : ReverseStar.ringCheck adjRow7618 orders7618_1066 = true := by decide +kernel
noncomputable def orders7619_1067 : Rules.Star.Rows := [[0, 1, 18, 17, 14, 15, 19, 20, 22], [4, 5, 6, 16, 15, 13, 17], [13, 14, 16, 21, 19], [6, 7, 21, 15, 14], [3, 4, 14, 13, 18], [1, 2, 3, 17, 13], [9, 10, 20, 13, 15, 21], [10, 11, 22, 13, 19], [7, 8, 9, 19, 15, 16], [0, 13, 20, 11, 12]]
theorem checkedRing7619_1067 : ReverseStar.ringCheck adjRow7619 orders7619_1067 = true := by decide +kernel
noncomputable def orders7620_1068 : Rules.Star.Rows := [[5, 6, 7, 22, 20, 18, 14, 15, 17], [0, 1, 16, 15, 13, 18, 19], [3, 17, 13, 14, 16], [1, 2, 3, 15, 14], [3, 4, 5, 13, 15], [13, 20, 21, 19, 14], [0, 14, 18, 21, 12], [9, 10, 21, 18, 13, 22], [10, 11, 12, 19, 18, 20], [7, 8, 9, 20, 13]]
theorem checkedRing7620_1068 : ReverseStar.ringCheck adjRow7620 orders7620_1068 = true := by decide +kernel
noncomputable def orders7621_1069 : Rules.Star.Rows := [[8, 9, 10, 21, 17, 14, 15], [3, 4, 16, 15, 13, 17, 18, 19, 20], [6, 7, 8, 13, 14, 16], [4, 5, 6, 15, 14], [13, 21, 22, 18, 14], [0, 19, 14, 17, 22], [0, 1, 20, 14, 18], [1, 2, 3, 14, 19], [10, 11, 12, 22, 17, 13], [0, 18, 17, 21, 12]]
theorem checkedRing7621_1069 : ReverseStar.ringCheck adjRow7621 orders7621_1069 = true := by decide +kernel
noncomputable def orders7622_1070 : Rules.Star.Rows := [[1, 2, 3, 16, 15, 14, 19, 18, 17], [7, 8, 19, 13, 15], [7, 14, 13, 16, 20], [3, 4, 5, 20, 15, 13], [0, 1, 13, 18, 21, 12], [13, 19, 22, 21, 17], [8, 9, 10, 22, 18, 13, 14], [5, 6, 7, 15, 16], [11, 12, 17, 18, 22], [10, 11, 21, 18, 19]]
theorem checkedRing7622_1070 : ReverseStar.ringCheck adjRow7622 orders7622_1070 = true := by decide +kernel
noncomputable def orders7623_1071 : Rules.Star.Rows := [[2, 3, 4, 15, 14, 17, 18, 21, 22], [7, 8, 9, 17, 13, 15, 16], [4, 5, 16, 14, 13], [5, 6, 7, 14, 15], [9, 19, 18, 13, 14], [13, 17, 19, 20, 21], [9, 10, 20, 18, 17], [10, 11, 12, 21, 18, 19], [0, 22, 13, 18, 20, 12], [0, 1, 2, 13, 21]]
theorem checkedRing7623_1071 : ReverseStar.ringCheck adjRow7623 orders7623_1071 = true := by decide +kernel
noncomputable def orders7624_1072 : Rules.Star.Rows := [[8, 9, 10, 20, 19, 18, 17, 14, 15], [3, 4, 5, 16, 15, 13, 17], [7, 8, 13, 14, 16], [5, 6, 7, 15, 14], [2, 3, 14, 13, 18, 22], [13, 19, 21, 22, 17], [12, 21, 18, 13, 20], [10, 11, 12, 19, 13], [0, 22, 18, 19, 12], [0, 1, 2, 17, 18, 21]]
theorem checkedRing7624_1072 : ReverseStar.ringCheck adjRow7624 orders7624_1072 = true := by decide +kernel
noncomputable def orders7625_1073 : Rules.Star.Rows := [[0, 1, 2, 22, 17, 14, 15], [8, 9, 10, 16, 15, 13, 17, 18, 19], [0, 13, 14, 16, 12], [10, 11, 12, 15, 14], [13, 22, 21, 18, 14], [4, 20, 19, 14, 17, 21], [6, 7, 8, 14, 18, 20], [4, 5, 6, 19, 18], [3, 4, 18, 17, 22], [2, 3, 21, 17, 13]]
theorem checkedRing7625_1073 : ReverseStar.ringCheck adjRow7625 orders7625_1073 = true := by decide +kernel
noncomputable def orders7626_1074 : Rules.Star.Rows := [[7, 8, 9, 17, 16, 14, 15, 18, 19], [0, 20, 15, 13, 16, 12], [2, 3, 22, 18, 13, 14, 20], [11, 12, 14, 13, 17], [9, 10, 11, 16, 13], [13, 15, 22, 21, 19], [6, 7, 13, 18, 21], [0, 1, 2, 15, 14], [5, 6, 19, 18, 22], [3, 4, 5, 21, 18, 15]]
theorem checkedRing7626_1074 : ReverseStar.ringCheck adjRow7626 orders7626_1074 = true := by decide +kernel
noncomputable def orders7627_1075 : Rules.Star.Rows := [[0, 12, 11, 22, 21, 19, 14, 15, 18], [4, 16, 15, 13, 19, 20, 5], [13, 14, 16, 17, 18], [3, 17, 15, 14, 4], [2, 18, 15, 16, 3], [0, 13, 15, 17, 2, 1], [7, 20, 14, 13, 21, 8], [5, 14, 19, 7, 6], [8, 19, 13, 22, 9], [9, 21, 13, 11, 10]]
theorem checkedRing7627_1075 : ReverseStar.ringCheck adjRow7627 orders7627_1075 = true := by decide +kernel
noncomputable def orders7628_1076 : Rules.Star.Rows := [[3, 4, 5, 17, 16, 14, 15], [0, 1, 15, 13, 16, 19, 20, 21, 22], [1, 2, 3, 13, 14], [13, 17, 18, 19, 14], [5, 6, 7, 18, 16, 13], [7, 8, 19, 16, 17], [8, 9, 20, 14, 16, 18], [9, 10, 21, 14, 19], [10, 11, 22, 14, 20], [0, 14, 21, 11, 12]]
theorem checkedRing7628_1076 : ReverseStar.ringCheck adjRow7628 orders7628_1076 = true := by decide +kernel
noncomputable def orders7629_1077 : Rules.Star.Rows := [[0, 1, 19, 18, 17, 16, 15, 14, 12], [11, 12, 13, 15, 20], [13, 16, 21, 20, 14], [6, 7, 22, 21, 15, 13, 17], [4, 5, 6, 16, 13, 18], [3, 4, 17, 13, 19], [1, 2, 3, 18, 13], [10, 11, 14, 15, 21], [9, 10, 20, 15, 16, 22], [7, 8, 9, 21, 16]]
theorem checkedRing7629_1077 : ReverseStar.ringCheck adjRow7629 orders7629_1077 = true := by decide +kernel
noncomputable def orders7630_1078 : Rules.Star.Rows := [[9, 10, 11, 17, 16, 14, 18, 21, 22], [3, 4, 19, 18, 13, 16, 15], [1, 2, 3, 14, 16], [0, 1, 15, 14, 13, 17], [0, 16, 13, 11, 12], [13, 14, 19, 20, 21], [4, 5, 20, 18, 14], [5, 6, 21, 18, 19], [6, 7, 22, 13, 18, 20], [7, 8, 9, 13, 21]]
theorem checkedRing7630_1078 : ReverseStar.ringCheck adjRow7630 orders7630_1078 = true := by decide +kernel
noncomputable def orders7631_1079 : Rules.Star.Rows := [[5, 6, 7, 17, 16, 15, 20, 19, 18], [10, 11, 20, 14, 16], [9, 10, 15, 14, 17], [7, 8, 9, 16, 14], [3, 4, 5, 14, 19], [3, 18, 14, 20, 21], [11, 23, 22, 21, 19, 14, 15], [1, 2, 3, 19, 20, 22], [0, 1, 21, 20, 23, 13], [11, 12, 13, 22, 20]]
theorem checkedRing7631_1079 : ReverseStar.ringCheck adjRow7631 orders7631_1079 = true := by decide +kernel
noncomputable def orders7632_1080 : Rules.Star.Rows := [[4, 5, 6, 17, 16, 15, 21, 22, 23], [0, 21, 14, 16, 19, 20, 13], [10, 19, 15, 14, 17, 18], [6, 7, 8, 18, 16, 14], [8, 9, 10, 16, 17], [10, 11, 20, 15, 16], [11, 12, 13, 15, 19], [0, 1, 22, 14, 15], [1, 2, 23, 14, 21], [2, 3, 4, 14, 22]]
theorem checkedRing7632_1080 : ReverseStar.ringCheck adjRow7632 orders7632_1080 = true := by decide +kernel
noncomputable def orders7633_1081 : Rules.Star.Rows := [[2, 17, 16, 15, 18, 19, 20], [8, 18, 14, 16, 23, 22, 21, 10, 9], [0, 23, 15, 14, 17], [0, 16, 14, 2, 1], [6, 19, 14, 15, 8, 7], [4, 20, 14, 18, 6, 5], [2, 14, 19, 4, 3], [10, 15, 22, 12, 11], [12, 21, 15, 23, 13], [0, 13, 22, 15, 16]]
theorem checkedRing7633_1081 : ReverseStar.ringCheck adjRow7633 orders7633_1081 = true := by decide +kernel
noncomputable def orders7634_1082 : Rules.Star.Rows := [[5, 6, 7, 19, 20, 15, 16, 17, 18], [1, 16, 14, 20, 22], [1, 2, 17, 14, 15], [2, 3, 18, 14, 16], [3, 4, 5, 14, 17], [7, 8, 9, 21, 20, 14], [11, 23, 22, 15, 14, 19, 21], [9, 10, 11, 20, 19], [0, 1, 15, 20, 23, 13], [11, 12, 13, 22, 20]]
theorem checkedRing7634_1082 : ReverseStar.ringCheck adjRow7634 orders7634_1082 = true := by decide +kernel
noncomputable def orders7635_1083 : Rules.Star.Rows := [[9, 10, 15, 16, 17, 18, 19, 20, 21], [10, 11, 12, 16, 14], [12, 23, 17, 14, 15], [0, 1, 2, 18, 14, 16, 23], [2, 3, 19, 14, 17], [3, 4, 22, 20, 14, 18], [6, 7, 21, 14, 19, 22], [7, 8, 9, 14, 20], [4, 5, 6, 20, 19], [0, 17, 16, 12, 13]]
theorem checkedRing7635_1083 : ReverseStar.ringCheck adjRow7635 orders7635_1083 = true := by decide +kernel
noncomputable def orders7636_1084 : Rules.Star.Rows := [[0, 1, 23, 22, 21, 20, 16, 15, 19], [11, 12, 19, 14, 16, 17, 18], [7, 8, 17, 15, 14, 20], [8, 9, 18, 15, 16], [9, 10, 11, 15, 17], [0, 14, 15, 12, 13], [5, 6, 7, 16, 14, 21], [4, 5, 20, 14, 22], [3, 4, 21, 14, 23], [1, 2, 3, 22, 14]]
theorem checkedRing7636_1084 : ReverseStar.ringCheck adjRow7636 orders7636_1084 = true := by decide +kernel
noncomputable def orders7637_1085 : Rules.Star.Rows := [[0, 1, 2, 15, 16, 17, 18, 19, 20], [2, 3, 4, 16, 14], [4, 5, 21, 17, 14, 15], [7, 18, 14, 16, 21], [7, 8, 9, 22, 19, 14, 17], [11, 23, 20, 14, 18, 22], [0, 14, 19, 23, 13], [5, 6, 7, 17, 16], [9, 10, 11, 19, 18], [11, 12, 13, 20, 19]]
theorem checkedRing7637_1085 : ReverseStar.ringCheck adjRow7637 orders7637_1085 = true := by decide +kernel
noncomputable def orders7638_1086 : Rules.Star.Rows := [[4, 5, 6, 20, 19, 18, 17, 16, 15], [2, 3, 4, 14, 16], [1, 2, 15, 14, 17, 21], [12, 13, 21, 16, 14, 18], [12, 17, 14, 19, 22], [8, 9, 23, 22, 18, 14, 20], [6, 7, 8, 19, 14], [0, 1, 16, 17, 13], [11, 12, 18, 19, 23], [9, 10, 11, 22, 19]]
theorem checkedRing7638_1086 : ReverseStar.ringCheck adjRow7638 orders7638_1086 = true := by decide +kernel
noncomputable def orders7639_1087 : Rules.Star.Rows := [[0, 1, 2, 23, 18, 14, 15], [7, 8, 9, 16, 15, 13, 18, 19, 20], [0, 13, 14, 16, 17], [9, 10, 11, 17, 15, 14], [0, 15, 16, 11, 12], [13, 23, 22, 19, 14], [4, 21, 20, 14, 18, 22], [6, 7, 14, 19, 21], [4, 5, 6, 20, 19], [3, 4, 19, 18, 23], [2, 3, 22, 18, 13]]
theorem checkedRing7639_1087 : ReverseStar.ringCheck adjRow7639 orders7639_1087 = true := by decide +kernel
noncomputable def orders7640_1088 : Rules.Star.Rows := [[4, 5, 6, 17, 15, 14, 18], [10, 11, 21, 20, 19, 18, 13, 15, 16], [8, 16, 14, 13, 17], [8, 9, 10, 14, 15], [6, 7, 8, 15, 13], [3, 4, 13, 14, 19], [2, 3, 18, 14, 20, 23], [14, 21, 22, 23, 19], [11, 12, 22, 20, 14], [0, 23, 20, 21, 12], [0, 1, 2, 19, 20, 22]]
theorem checkedRing7640_1088 : ReverseStar.ringCheck adjRow7640 orders7640_1088 = true := by decide +kernel
noncomputable def orders7641_1089 : Rules.Star.Rows := [[5, 6, 7, 14, 15, 16, 17, 18, 21], [7, 8, 9, 23, 22, 15, 13], [12, 16, 13, 14, 22], [0, 19, 17, 13, 15, 12], [13, 16, 19, 20, 18], [2, 3, 21, 13, 17, 20], [0, 1, 20, 17, 16], [1, 2, 18, 17, 19], [3, 4, 5, 13, 18], [11, 12, 15, 14, 23], [9, 10, 11, 22, 14]]
theorem checkedRing7641_1089 : ReverseStar.ringCheck adjRow7641 orders7641_1089 = true := by decide +kernel
noncomputable def orders7642_1090 : Rules.Star.Rows := [[0, 1, 21, 17, 14, 15, 16], [8, 9, 10, 15, 13, 17, 18, 19, 22], [10, 11, 16, 13, 14], [0, 13, 15, 11, 12], [13, 21, 20, 18, 14], [3, 4, 19, 14, 17, 20], [4, 23, 22, 14, 18], [2, 3, 18, 17, 21], [1, 2, 20, 17, 13], [6, 7, 8, 14, 19, 23], [4, 5, 6, 22, 19]]
theorem checkedRing7642_1090 : ReverseStar.ringCheck adjRow7642 orders7642_1090 = true := by decide +kernel
noncomputable def orders7643_1091 : Rules.Star.Rows := [[7, 8, 18, 17, 16, 15, 14, 19, 20], [3, 4, 19, 13, 15, 22, 23], [13, 16, 21, 22, 14], [12, 21, 15, 13, 17], [10, 11, 12, 16, 13, 18], [8, 9, 10, 17, 13], [4, 5, 20, 13, 14], [5, 6, 7, 13, 19], [0, 22, 15, 16, 12], [0, 1, 23, 14, 15, 21], [1, 2, 3, 14, 22]]
theorem checkedRing7643_1091 : ReverseStar.ringCheck adjRow7643 orders7643_1091 = true := by decide +kernel
noncomputable def orders7644_1092 : Rules.Star.Rows := [[3, 4, 19, 14, 16, 15, 21, 22, 23], [7, 8, 17, 16, 13, 19, 20], [11, 12, 21, 13, 16, 18], [13, 14, 17, 18, 15], [8, 9, 18, 16, 14], [9, 10, 11, 15, 16, 17], [4, 5, 20, 14, 13], [5, 6, 7, 14, 19], [0, 22, 13, 15, 12], [0, 1, 23, 13, 21], [1, 2, 3, 13, 22]]
theorem checkedRing7644_1092 : ReverseStar.ringCheck adjRow7644 orders7644_1092 = true := by decide +kernel
noncomputable def orders7645_1093 : Rules.Star.Rows := [[4, 5, 16, 15, 14, 20, 21, 19, 17], [8, 9, 20, 13, 15], [7, 8, 14, 13, 16], [5, 6, 7, 15, 13], [2, 3, 4, 13, 19, 18], [0, 1, 2, 17, 19], [0, 18, 17, 13, 21, 23, 12], [9, 10, 22, 21, 13, 14], [13, 20, 22, 23, 19], [10, 11, 23, 21, 20], [11, 12, 19, 21, 22]]
theorem checkedRing7645_1093 : ReverseStar.ringCheck adjRow7645 orders7645_1093 = true := by decide +kernel
noncomputable def orders7646_1094 : Rules.Star.Rows := [[5, 6, 19, 18, 14, 16, 15, 20, 21], [9, 10, 11, 17, 16, 13, 18], [0, 1, 23, 20, 13, 16], [0, 15, 13, 14, 17], [0, 16, 14, 11, 12], [8, 9, 14, 13, 19], [6, 7, 8, 18, 13], [13, 15, 23, 22, 21], [4, 5, 13, 20, 22], [3, 4, 21, 20, 23], [1, 2, 3, 22, 20, 15]]
theorem checkedRing7646_1094 : ReverseStar.ringCheck adjRow7646 orders7646_1094 = true := by decide +kernel
noncomputable def orders7647_1095 : Rules.Star.Rows := [[9, 10, 11, 22, 21, 20, 14, 15, 16], [3, 4, 18, 19, 15, 13, 20], [13, 14, 19, 17, 16], [8, 9, 13, 15, 17], [7, 8, 16, 15, 19], [4, 5, 6, 19, 14], [6, 7, 17, 15, 14, 18], [3, 14, 13, 21, 23], [0, 1, 23, 20, 13, 22], [0, 21, 13, 11, 12], [1, 2, 3, 20, 21]]
theorem checkedRing7647_1095 : ReverseStar.ringCheck adjRow7647 orders7647_1095 = true := by decide +kernel
noncomputable def orders7648_1096 : Rules.Star.Rows := [[6, 7, 19, 14, 17, 16, 18, 15, 21], [9, 10, 11, 20, 17, 13, 19], [3, 4, 21, 13, 18, 22], [0, 23, 18, 13, 17], [0, 16, 13, 14, 20], [13, 16, 23, 22, 15], [7, 8, 9, 14, 13], [0, 17, 14, 11, 12], [4, 5, 6, 13, 15], [1, 2, 3, 15, 18, 23], [0, 1, 22, 18, 16]]
theorem checkedRing7648_1096 : ReverseStar.ringCheck adjRow7648 orders7648_1096 = true := by decide +kernel
noncomputable def orders7649_1097 : Rules.Star.Rows := [[5, 6, 7, 20, 19, 14, 16, 15, 21], [10, 11, 17, 16, 13, 19], [0, 23, 22, 21, 13, 16, 18], [13, 14, 17, 18, 15], [11, 12, 18, 16, 14], [0, 15, 16, 17, 12], [9, 10, 14, 13, 20], [7, 8, 9, 19, 13], [3, 4, 5, 13, 15, 22], [2, 3, 21, 15, 23], [0, 1, 2, 22, 15]]
theorem checkedRing7649_1097 : ReverseStar.ringCheck adjRow7649 orders7649_1097 = true := by decide +kernel
noncomputable def orders7650_1098 : Rules.Star.Rows := [[7, 8, 9, 19, 18, 17, 16, 15, 14], [5, 6, 7, 13, 15], [4, 5, 14, 13, 16], [3, 4, 15, 13, 17], [2, 3, 16, 13, 18, 20], [13, 19, 21, 20, 17], [9, 10, 23, 22, 21, 18, 13], [1, 2, 17, 18, 21], [1, 20, 18, 19, 22], [0, 1, 21, 19, 23, 12], [10, 11, 12, 22, 19]]
theorem checkedRing7650_1098 : ReverseStar.ringCheck adjRow7650 orders7650_1098 = true := by decide +kernel
noncomputable def orders7651_1099 : Rules.Star.Rows := [[1, 2, 20, 19, 14, 15, 16], [9, 10, 17, 15, 13, 19, 21, 22, 23], [13, 14, 17, 18, 16], [0, 1, 13, 15, 18], [10, 11, 12, 18, 15, 14], [0, 16, 15, 17, 12], [4, 21, 14, 13, 20], [2, 3, 4, 19, 13], [4, 5, 22, 14, 19], [5, 6, 7, 23, 14, 21], [7, 8, 9, 14, 22]]
theorem checkedRing7651_1099 : ReverseStar.ringCheck adjRow7651 orders7651_1099 = true := by decide +kernel
noncomputable def orders7653_1100 : Rules.Star.Rows := [[8, 9, 10, 19, 14, 15, 17], [3, 4, 18, 15, 13, 19, 20, 21, 23], [13, 14, 18, 16, 17], [5, 6, 17, 15, 18], [6, 7, 8, 13, 15, 16], [4, 5, 16, 15, 14], [10, 11, 22, 20, 14, 13], [0, 21, 14, 19, 22], [0, 1, 23, 14, 20], [0, 20, 19, 11, 12], [1, 2, 3, 14, 21]]
theorem checkedRing7653_1100 : ReverseStar.ringCheck adjRow7653 orders7653_1100 = true := by decide +kernel
noncomputable def orders7654_1101 : Rules.Star.Rows := [[6, 7, 8, 23, 22, 21, 18, 14, 15], [1, 17, 16, 15, 13, 18, 19], [5, 6, 13, 14, 16], [3, 4, 5, 15, 14, 17], [1, 2, 3, 16, 14], [13, 21, 20, 19, 14], [0, 1, 14, 18, 20], [0, 19, 18, 21, 12], [11, 12, 20, 18, 13, 22], [10, 11, 21, 13, 23], [8, 9, 10, 22, 13]]
theorem checkedRing7654_1101 : ReverseStar.ringCheck adjRow7654 orders7654_1101 = true := by decide +kernel
noncomputable def orders7655_1102 : Rules.Star.Rows := [[1, 2, 3, 14, 15, 16, 17, 18, 19], [3, 4, 20, 15, 13], [6, 7, 16, 13, 14, 20], [7, 8, 17, 13, 15], [8, 9, 23, 21, 18, 13, 16], [13, 17, 21, 22, 19], [0, 1, 13, 18, 22, 12], [4, 5, 6, 15, 14], [11, 22, 18, 17, 23], [11, 12, 19, 18, 21], [9, 10, 11, 21, 17]]
theorem checkedRing7655_1102 : ReverseStar.ringCheck adjRow7655 orders7655_1102 = true := by decide +kernel
noncomputable def orders7656_1103 : Rules.Star.Rows := [[3, 4, 16, 15, 14, 21, 22], [10, 11, 12, 21, 13, 15, 18, 19, 20], [13, 16, 17, 18, 14], [4, 5, 17, 15, 13], [5, 6, 18, 15, 16], [6, 7, 19, 14, 15, 17], [7, 8, 20, 14, 18], [8, 9, 10, 14, 19], [0, 23, 22, 13, 14, 12], [2, 3, 13, 21, 23], [0, 1, 2, 22, 21]]
theorem checkedRing7656_1103 : ReverseStar.ringCheck adjRow7656 orders7656_1103 = true := by decide +kernel
noncomputable def orders7657_1104 : Rules.Star.Rows := [[0, 1, 2, 21, 20, 18, 14, 15, 16], [7, 8, 9, 19, 15, 13, 18], [13, 14, 19, 17, 16], [0, 13, 15, 17, 12], [11, 12, 16, 15, 19], [7, 14, 13, 20, 23], [9, 10, 11, 17, 15, 14], [5, 23, 18, 13, 21, 22], [2, 3, 22, 20, 13], [3, 4, 5, 20, 21], [5, 6, 7, 18, 20]]
theorem checkedRing7657_1104 : ReverseStar.ringCheck adjRow7657 orders7657_1104 = true := by decide +kernel
noncomputable def orders7658_1105 : Rules.Star.Rows := [[6, 7, 20, 19, 18, 17, 16, 14, 15], [2, 3, 4, 15, 13, 16, 23], [4, 5, 6, 13, 14], [13, 17, 22, 23, 14], [12, 22, 16, 13, 18], [11, 12, 17, 13, 19], [11, 18, 13, 20, 21], [7, 8, 9, 21, 19, 13], [9, 10, 11, 19, 20], [0, 23, 16, 17, 12], [0, 1, 2, 14, 16, 22]]
theorem checkedRing7658_1105 : ReverseStar.ringCheck adjRow7658 orders7658_1105 = true := by decide +kernel
noncomputable def orders7659_1106 : Rules.Star.Rows := [[4, 5, 6, 18, 15, 14, 19, 21, 22], [10, 11, 20, 19, 13, 15, 16], [13, 18, 17, 16, 14], [9, 10, 14, 15, 17], [8, 9, 16, 15, 18], [6, 7, 8, 17, 15, 13], [0, 21, 13, 14, 20], [0, 19, 14, 11, 12], [0, 1, 23, 22, 13, 19], [3, 4, 13, 21, 23], [1, 2, 3, 22, 21]]
theorem checkedRing7659_1106 : ReverseStar.ringCheck adjRow7659 orders7659_1106 = true := by decide +kernel
noncomputable def orders7660_1107 : Rules.Star.Rows := [[6, 7, 8, 19, 18, 17, 16, 15, 14], [4, 5, 6, 13, 15], [4, 14, 13, 16, 20], [13, 17, 21, 20, 15], [0, 1, 21, 16, 13, 18, 12], [11, 12, 17, 13, 19, 22], [8, 23, 22, 18, 13], [3, 4, 15, 16, 21], [1, 2, 3, 20, 16, 17], [10, 11, 18, 19, 23], [8, 9, 10, 22, 19]]
theorem checkedRing7660_1107 : ReverseStar.ringCheck adjRow7660 orders7660_1107 = true := by decide +kernel
noncomputable def orders7661_1108 : Rules.Star.Rows := [[9, 10, 20, 19, 14, 15, 18], [3, 4, 5, 17, 15, 13, 19, 21, 22], [13, 14, 17, 16, 18], [6, 7, 18, 15, 17], [5, 6, 16, 15, 14], [7, 8, 9, 13, 15, 16], [12, 21, 14, 13, 20], [10, 11, 12, 19, 13], [0, 23, 22, 14, 19, 12], [2, 3, 14, 21, 23], [0, 1, 2, 22, 21]]
theorem checkedRing7661_1108 : ReverseStar.ringCheck adjRow7661 orders7661_1108 = true := by decide +kernel
noncomputable def orders7662_1109 : Rules.Star.Rows := [[0, 13, 18, 24, 15, 23, 22], [4, 23, 14, 24, 16], [4, 15, 24, 17, 5], [5, 16, 24, 7, 6], [13, 21, 19, 24, 14], [10, 20, 24, 18, 21, 11], [8, 24, 19, 10, 9], [11, 19, 18, 13, 12], [0, 14, 23, 2, 1], [2, 22, 14, 15, 4, 3], [7, 17, 16, 15, 14, 18, 19, 20, 8]]
theorem checkedRing7662_1109 : ReverseStar.ringCheck adjRow7662 orders7662_1109 = true := by decide +kernel
noncomputable def orders7663_1110 : Rules.Star.Rows := [[3, 4, 5, 19, 16, 15, 21, 22, 23], [13, 21, 14, 16, 17, 18, 24], [8, 17, 15, 14, 19, 20], [8, 9, 10, 18, 15, 16], [10, 11, 24, 15, 17], [5, 6, 20, 16, 14], [6, 7, 8, 16, 19], [0, 22, 14, 15, 13], [0, 1, 23, 14, 21], [1, 2, 3, 14, 22], [11, 12, 13, 15, 18]]
theorem checkedRing7663_1110 : ReverseStar.ringCheck adjRow7663 orders7663_1110 = true := by decide +kernel
noncomputable def orders7664_1111 : Rules.Star.Rows := [[8, 9, 21, 20, 19, 18, 17, 16, 15], [6, 7, 8, 14, 16], [5, 6, 15, 14, 17], [4, 5, 16, 14, 18], [3, 4, 17, 14, 19], [2, 3, 18, 14, 20], [2, 19, 14, 21, 22, 23, 24], [9, 10, 11, 22, 20, 14], [11, 12, 13, 23, 20, 21], [0, 24, 20, 22, 13], [0, 1, 2, 20, 23]]
theorem checkedRing7664_1111 : ReverseStar.ringCheck adjRow7664 orders7664_1111 = true := by decide +kernel
noncomputable def orders7665_1112 : Rules.Star.Rows := [[5, 19, 18, 17, 16, 15, 10, 21, 20], [10, 14, 16, 12, 11], [12, 15, 14, 17, 13], [0, 13, 16, 14, 18, 22, 1], [14, 19, 23, 22, 17], [3, 23, 18, 14, 5, 4], [5, 14, 21, 24, 7, 6], [9, 24, 20, 14, 10], [1, 17, 18, 23, 2], [2, 22, 18, 19, 3], [7, 20, 21, 9, 8]]
theorem checkedRing7665_1112 : ReverseStar.ringCheck adjRow7665 orders7665_1112 = true := by decide +kernel
noncomputable def orders7666_1113 : Rules.Star.Rows := [[9, 10, 11, 22, 21, 20, 18, 15, 16], [5, 17, 16, 14, 18, 19, 24], [7, 8, 9, 14, 15, 17], [5, 6, 7, 16, 15], [2, 19, 15, 14, 20, 23], [2, 3, 24, 15, 18], [0, 23, 18, 14, 21], [0, 20, 14, 22, 13], [11, 12, 13, 21, 14], [0, 1, 2, 18, 20], [3, 4, 5, 15, 19]]
theorem checkedRing7666_1113 : ReverseStar.ringCheck adjRow7666 orders7666_1113 = true := by decide +kernel
noncomputable def orders7667_1114 : Rules.Star.Rows := [[5, 6, 7, 17, 16, 15, 18, 19, 20], [0, 18, 14, 16, 21, 22, 23], [9, 21, 15, 14, 17], [7, 8, 9, 16, 14], [0, 24, 19, 14, 15], [2, 3, 20, 14, 18, 24], [3, 4, 5, 14, 19], [9, 10, 11, 22, 15, 16], [11, 12, 23, 15, 21], [0, 15, 22, 12, 13], [0, 1, 2, 19, 18]]
theorem checkedRing7667_1114 : ReverseStar.ringCheck adjRow7667 orders7667_1114 = true := by decide +kernel
noncomputable def orders7668_1115 : Rules.Star.Rows := [[0, 18, 19, 21, 20, 8, 15, 16, 22], [8, 9, 17, 16, 14], [14, 15, 17, 23, 22], [9, 10, 23, 16, 15], [0, 1, 2, 19, 14], [2, 3, 21, 14, 18], [7, 8, 14, 21, 24], [3, 4, 5, 24, 20, 14, 19], [0, 14, 16, 23, 12, 13], [10, 11, 12, 22, 16, 17], [5, 6, 7, 20, 21]]
theorem checkedRing7668_1115 : ReverseStar.ringCheck adjRow7668 orders7668_1115 = true := by decide +kernel
noncomputable def orders7669_1116 : Rules.Star.Rows := [[11, 12, 20, 19, 15, 16, 17], [6, 7, 16, 14, 19, 21, 22, 23, 24], [7, 18, 17, 14, 15], [9, 10, 11, 14, 16, 18], [7, 8, 9, 17, 16], [0, 21, 15, 14, 20], [0, 19, 14, 12, 13], [0, 1, 22, 15, 19], [1, 2, 23, 15, 21], [2, 3, 4, 24, 15, 22], [4, 5, 6, 15, 23]]
theorem checkedRing7669_1116 : ReverseStar.ringCheck adjRow7669 orders7669_1116 = true := by decide +kernel
noncomputable def orders7670_1117 : Rules.Star.Rows := [[3, 4, 16, 15, 21, 23, 24], [11, 22, 21, 14, 16, 17, 18, 19, 20], [4, 5, 17, 15, 14], [5, 6, 18, 15, 16], [6, 7, 8, 19, 15, 17], [8, 9, 20, 15, 18], [9, 10, 11, 15, 19], [0, 23, 14, 15, 22, 13], [11, 12, 13, 21, 15], [0, 1, 24, 14, 21], [1, 2, 3, 14, 23]]
theorem checkedRing7670_1117 : ReverseStar.ringCheck adjRow7670 orders7670_1117 = true := by decide +kernel
noncomputable def orders7671_1118 : Rules.Star.Rows := [[9, 10, 21, 20, 19, 18, 17, 16, 15], [7, 8, 9, 14, 16], [6, 7, 15, 14, 17], [4, 5, 6, 16, 14, 18], [3, 4, 17, 14, 19], [2, 3, 18, 14, 20], [2, 19, 14, 21, 22, 23, 24], [10, 11, 22, 20, 14], [11, 12, 13, 23, 20, 21], [0, 24, 20, 22, 13], [0, 1, 2, 20, 23]]
theorem checkedRing7671_1118 : ReverseStar.ringCheck adjRow7671 orders7671_1118 = true := by decide +kernel
noncomputable def orders7672_1119 : Rules.Star.Rows := [[7, 8, 21, 20, 19, 16, 15, 17, 18], [4, 17, 14, 16, 22, 23, 24], [12, 13, 22, 15, 14, 19], [4, 5, 18, 14, 15], [5, 6, 7, 14, 17], [11, 12, 16, 14, 20], [10, 11, 19, 14, 21], [8, 9, 10, 20, 14], [0, 23, 15, 16, 13], [0, 1, 2, 24, 15, 22], [2, 3, 4, 15, 23]]
theorem checkedRing7672_1119 : ReverseStar.ringCheck adjRow7672 orders7672_1119 = true := by decide +kernel
noncomputable def orders7673_1120 : Rules.Star.Rows := [[8, 16, 15, 12, 18, 19, 20, 21, 23], [11, 12, 14, 16, 17], [8, 9, 17, 15, 14], [9, 10, 11, 15, 16], [0, 19, 14, 12, 13], [0, 1, 20, 14, 18], [1, 2, 3, 22, 21, 14, 19], [14, 20, 22, 24, 23], [3, 4, 24, 21, 20], [6, 7, 8, 14, 21, 24], [4, 5, 6, 23, 21, 22]]
theorem checkedRing7673_1120 : ReverseStar.ringCheck adjRow7673 orders7673_1120 = true := by decide +kernel
noncomputable def orders7674_1121 : Rules.Star.Rows := [[4, 5, 6, 17, 16, 15, 19, 22, 23], [10, 11, 21, 20, 19, 14, 16], [9, 10, 15, 14, 17, 18], [6, 7, 18, 16, 14], [7, 8, 9, 16, 17], [0, 22, 14, 15, 20], [0, 19, 15, 21, 13], [11, 12, 13, 20, 15], [0, 24, 23, 14, 19], [2, 3, 4, 14, 22, 24], [0, 1, 2, 23, 22]]
theorem checkedRing7674_1121 : ReverseStar.ringCheck adjRow7674 orders7674_1121 = true := by decide +kernel
noncomputable def orders7675_1122 : Rules.Star.Rows := [[8, 9, 10, 21, 20, 19, 15, 16, 17], [3, 4, 16, 14, 19, 23, 24], [4, 18, 17, 14, 15], [6, 7, 8, 14, 16, 18], [4, 5, 6, 17, 16], [0, 23, 15, 14, 20], [0, 19, 14, 21, 22], [10, 11, 12, 22, 20, 14], [0, 20, 21, 12, 13], [0, 1, 24, 15, 19], [1, 2, 3, 15, 23]]
theorem checkedRing7675_1122 : ReverseStar.ringCheck adjRow7675 orders7675_1122 = true := by decide +kernel
noncomputable def orders7676_1123 : Rules.Star.Rows := [[0, 18, 20, 23, 19, 8, 15, 16, 21], [8, 9, 17, 16, 14], [14, 15, 17, 22, 21], [9, 10, 22, 16, 15], [0, 1, 24, 20, 14], [6, 7, 8, 14, 23], [3, 4, 5, 23, 14, 18, 24], [0, 14, 16, 22, 12, 13], [10, 11, 12, 21, 16, 17], [5, 6, 19, 14, 20], [1, 2, 3, 20, 18]]
theorem checkedRing7676_1123 : ReverseStar.ringCheck adjRow7676 orders7676_1123 = true := by decide +kernel
noncomputable def orders7677_1124 : Rules.Star.Rows := [[0, 13, 19, 15, 16, 21, 22, 23, 24], [10, 18, 17, 16, 14, 19, 20], [6, 21, 14, 15, 17, 7], [7, 16, 15, 18, 8], [8, 17, 15, 10, 9], [12, 20, 15, 14, 13], [10, 15, 19, 12, 11], [5, 22, 14, 16, 6], [3, 23, 14, 21, 5, 4], [2, 24, 14, 22, 3], [0, 14, 23, 2, 1]]
theorem checkedRing7677_1124 : ReverseStar.ringCheck adjRow7677 orders7677_1124 = true := by decide +kernel
noncomputable def orders7678_1125 : Rules.Star.Rows := [[7, 8, 9, 16, 15, 19, 20, 21, 22], [0, 23, 19, 14, 16, 17, 18], [9, 10, 17, 15, 14], [10, 11, 12, 18, 15, 16], [0, 15, 17, 12, 13], [2, 20, 14, 15, 23], [2, 3, 24, 21, 14, 19], [5, 22, 14, 20, 24], [5, 6, 7, 14, 21], [0, 1, 2, 19, 15], [3, 4, 5, 21, 20]]
theorem checkedRing7678_1125 : ReverseStar.ringCheck adjRow7678 orders7678_1125 = true := by decide +kernel
noncomputable def orders7679_1126 : Rules.Star.Rows := [[5, 6, 21, 20, 18, 17, 16, 15, 22], [0, 1, 24, 23, 22, 14, 16], [0, 15, 14, 17, 13], [12, 13, 16, 14, 18, 19], [9, 10, 19, 17, 14, 20], [10, 11, 12, 17, 18], [8, 9, 18, 14, 21], [6, 7, 8, 20, 14], [4, 5, 14, 15, 23], [3, 4, 22, 15, 24], [1, 2, 3, 23, 15]]
theorem checkedRing7679_1126 : ReverseStar.ringCheck adjRow7679 orders7679_1126 = true := by decide +kernel
end DFlat.Cartwheel.Cover

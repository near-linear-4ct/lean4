import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive1038 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 5, 3, 4, 7, 2],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hitFive1038 : Blocked catalogue pc1038 :=
  Cover.sound (c := witnessFive1038) (by decide +kernel)

theorem readyFive1038 : Ready5 catalogue pc1038 :=
  Cover.ready5 (c := witnessFive1038) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1047 : Cover := (.leaf 103 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 5, 11, 6, 8, 1, 3, 2],[[5, 15, 13, 7, 6], [7, 13, 14, 18, 9, 8], [11, 15, 14, 12, 7], [3, 17, 16, 18, 12, 13, 15], [3, 14, 13, 11, 5, 4], [0, 10, 18, 14, 17, 1], [1, 16, 14, 3, 2], [9, 12, 14, 16, 10]]⟩)

theorem hitFive1047 : Blocked catalogue pc1047 :=
  Cover.sound (c := witnessFive1047) (by decide +kernel)

theorem readyFive1047 : Ready5 catalogue pc1047 :=
  Cover.ready5 (c := witnessFive1047) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1067 : Cover := (.split 1 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 2, 5, 4],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 3, 5, 10],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩))

theorem hitFive1067 : Blocked catalogue pc1067 :=
  Cover.sound (c := witnessFive1067) (by decide +kernel)

theorem readyFive1067 : Ready5 catalogue pc1067 :=
  Cover.ready5 (c := witnessFive1067) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1075 : Cover := (.leaf 47 ⟨[0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 2, 10, 1, 4, 7, 5, 3],[[7, 8, 12, 15, 6], [6, 15, 14, 13, 5], [9, 16, 15, 10, 8], [4, 5, 11, 14, 3], [2, 3, 13, 11, 15, 1], [14, 11, 6, 10, 12, 16, 1], [1, 15, 12, 9, 0]]⟩)

theorem hitFive1075 : Blocked catalogue pc1075 :=
  Cover.sound (c := witnessFive1075) (by decide +kernel)

theorem readyFive1075 : Ready5 catalogue pc1075 :=
  Cover.ready5 (c := witnessFive1075) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1079 : Cover := (.leaf 332 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 7, 8, 3, 6, 2, 5, 9],[[7, 17, 18, 13, 8], [8, 12, 18, 16, 14, 9], [9, 13, 16, 19, 11, 10], [2, 16, 18, 4, 3], [1, 19, 14, 13, 18, 15, 2], [5, 18, 12, 7, 6], [4, 15, 16, 13, 12, 17, 5], [0, 11, 14, 16, 1]]⟩)

theorem hitFive1079 : Blocked catalogue pc1079 :=
  Cover.sound (c := witnessFive1079) (by decide +kernel)

theorem readyFive1079 : Ready5 catalogue pc1079 :=
  Cover.ready5 (c := witnessFive1079) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1081 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 1, 6, 3],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1081 : Blocked catalogue pc1081 :=
  Cover.sound (c := witnessFive1081) (by decide +kernel)

theorem readyFive1081 : Ready5 catalogue pc1081 :=
  Cover.ready5 (c := witnessFive1081) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1082 : Cover := (.split 1 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 1, 6, 3],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 43 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 11, 8, 6, 5],[[2, 10, 13, 11, 1], [3, 4, 13, 9, 2], [9, 13, 12, 14, 1], [7, 8, 14, 11, 13, 6], [5, 6, 12, 11, 9, 10, 4], [1, 11, 12, 8, 0]]⟩))

theorem hitFive1082 : Blocked catalogue pc1082 :=
  Cover.sound (c := witnessFive1082) (by decide +kernel)

theorem readyFive1082 : Ready5 catalogue pc1082 :=
  Cover.ready5 (c := witnessFive1082) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1091 : Cover := (.leaf 632 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 7, 9, 10, 2, 1, 6, 4, 3, 11],[[9, 22, 19, 14, 15, 8], [4, 16, 15, 13, 19, 18, 3], [7, 8, 13, 14, 16, 6], [5, 6, 15, 14, 4], [1, 18, 19, 21, 12, 0], [2, 3, 14, 19, 17, 1], [13, 22, 20, 21, 17, 18, 14], [11, 21, 19, 22, 10], [12, 17, 19, 20, 11], [10, 20, 19, 13, 9]]⟩)

theorem hitFive1091 : Blocked catalogue pc1091 :=
  Cover.sound (c := witnessFive1091) (by decide +kernel)

theorem readyFive1091 : Ready5 catalogue pc1091 :=
  Cover.ready5 (c := witnessFive1091) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

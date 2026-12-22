import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive1130 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 3, 1, 2, 7, 12],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hitFive1130 : Blocked catalogue pc1130 :=
  Cover.sound (c := witnessFive1130) (by decide +kernel)

theorem readyFive1130 : Ready5 catalogue pc1130 :=
  Cover.ready5 (c := witnessFive1130) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1139 : Cover := (.leaf 103 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 11, 6, 8, 5, 1, 4],[[6, 7, 13, 15, 5], [8, 9, 18, 14, 13, 7], [7, 12, 14, 15, 11], [15, 13, 12, 18, 16, 17, 3], [4, 5, 11, 13, 14, 3], [1, 17, 14, 18, 10, 0], [2, 3, 14, 16, 1], [10, 16, 14, 12, 9]]⟩)

theorem hitFive1139 : Blocked catalogue pc1139 :=
  Cover.sound (c := witnessFive1139) (by decide +kernel)

theorem readyFive1139 : Ready5 catalogue pc1139 :=
  Cover.ready5 (c := witnessFive1139) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1159 : Cover := (.leaf 332 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 1, 11, 5, 8, 4, 2],[[8, 13, 18, 17, 7], [9, 14, 16, 18, 12, 8], [10, 11, 19, 16, 13, 9], [3, 4, 18, 16, 2], [2, 15, 18, 13, 14, 19, 1], [6, 7, 12, 18, 5], [5, 17, 12, 13, 16, 15, 4], [1, 16, 14, 11, 0]]⟩)

theorem hitFive1159 : Blocked catalogue pc1159 :=
  Cover.sound (c := witnessFive1159) (by decide +kernel)

theorem readyFive1159 : Ready5 catalogue pc1159 :=
  Cover.ready5 (c := witnessFive1159) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1175 : Cover := (.leaf 332 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 1, 11, 5, 8, 4, 2],[[7, 17, 18, 13, 8], [8, 12, 18, 16, 14, 9], [9, 13, 16, 19, 11, 10], [2, 16, 18, 4, 3], [1, 19, 14, 13, 18, 15, 2], [5, 18, 12, 7, 6], [4, 15, 16, 13, 12, 17, 5], [0, 11, 14, 16, 1]]⟩)

theorem hitFive1175 : Blocked catalogue pc1175 :=
  Cover.sound (c := witnessFive1175) (by decide +kernel)

theorem readyFive1175 : Ready5 catalogue pc1175 :=
  Cover.ready5 (c := witnessFive1175) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1191 : Cover := (.split 1 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 8, 2, 3, 4, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 3, 8, 4, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩))

theorem hitFive1191 : Blocked catalogue pc1191 :=
  Cover.sound (c := witnessFive1191) (by decide +kernel)

theorem readyFive1191 : Ready5 catalogue pc1191 :=
  Cover.ready5 (c := witnessFive1191) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1199 : Cover := (.split 1 (.leaf 41 ⟨[0, 0, 0, 0, 5, 0, 0, 0, 0, 1, 2, 3, 7, 6, 4, 8],[[5, 11, 10, 14, 4], [8, 14, 9, 11, 7], [6, 7, 10, 9, 5], [2, 13, 14, 15, 1], [3, 4, 14, 12, 2], [9, 10, 8, 15, 12, 13, 4], [1, 12, 14, 8, 0]]⟩) (.leaf 47 ⟨[0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 8, 2, 7, 3, 1, 4, 6],[[7, 8, 12, 15, 6], [6, 15, 14, 13, 5], [9, 16, 15, 10, 8], [4, 5, 11, 14, 3], [2, 3, 13, 11, 15, 1], [14, 11, 6, 10, 12, 16, 1], [1, 15, 12, 9, 0]]⟩))

theorem hitFive1199 : Blocked catalogue pc1199 :=
  Cover.sound (c := witnessFive1199) (by decide +kernel)

theorem readyFive1199 : Ready5 catalogue pc1199 :=
  Cover.ready5 (c := witnessFive1199) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1203 : Cover := (.split 2 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 8, 5, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 8, 5, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩))

theorem hitFive1203 : Blocked catalogue pc1203 :=
  Cover.sound (c := witnessFive1203) (by decide +kernel)

theorem readyFive1203 : Ready5 catalogue pc1203 :=
  Cover.ready5 (c := witnessFive1203) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1205 : Cover := (.split 2 (.split 3 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 8, 5, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 8, 5, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)) (.split 3 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 8, 5, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 8, 5, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)))

theorem hitFive1205 : Blocked catalogue pc1205 :=
  Cover.sound (c := witnessFive1205) (by decide +kernel)

theorem readyFive1205 : Ready5 catalogue pc1205 :=
  Cover.ready5 (c := witnessFive1205) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

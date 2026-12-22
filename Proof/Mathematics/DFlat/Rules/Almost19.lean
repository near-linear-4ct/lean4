import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive1007 : Cover := (.split 1 (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 3, 2, 4, 6, 1],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩) (.leaf 3210 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 8, 3, 9, 10, 2, 11, 1],[[0, 21, 14, 15, 17, 18, 1], [16, 20, 15, 13, 21, 19, 9], [5, 17, 13, 14, 20, 6], [7, 20, 14, 9, 8], [3, 18, 13, 15, 5, 4], [1, 13, 17, 3, 2], [9, 14, 21, 11, 10], [6, 15, 14, 16, 7], [12, 11, 19, 14, 13, 0]]⟩))

theorem hitFive1007 : Blocked catalogue pc1007 :=
  Cover.sound (c := witnessFive1007) (by decide +kernel)

theorem readyFive1007 : Ready5 catalogue pc1007 :=
  Cover.ready5 (c := witnessFive1007) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1015 : Cover := (.leaf 3444 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 10, 9, 8, 6, 1, 11, 2, 4, 3],[[8, 18, 17, 16, 15, 14, 7], [6, 7, 13, 15, 5], [4, 5, 14, 13, 16, 3], [3, 15, 13, 17, 19, 2], [13, 18, 20, 22, 21, 19, 16], [9, 10, 20, 17, 13, 8], [2, 16, 17, 21, 1], [11, 22, 17, 18, 10], [1, 19, 17, 22, 12, 0], [12, 21, 17, 20, 11]]⟩)

theorem hitFive1015 : Blocked catalogue pc1015 :=
  Cover.sound (c := witnessFive1015) (by decide +kernel)

theorem readyFive1015 : Ready5 catalogue pc1015 :=
  Cover.ready5 (c := witnessFive1015) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1023 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 4, 2, 3, 6, 1],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hitFive1023 : Blocked catalogue pc1023 :=
  Cover.sound (c := witnessFive1023) (by decide +kernel)

theorem readyFive1023 : Ready5 catalogue pc1023 :=
  Cover.ready5 (c := witnessFive1023) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1027 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 5, 3, 4, 7, 2],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hitFive1027 : Blocked catalogue pc1027 :=
  Cover.sound (c := witnessFive1027) (by decide +kernel)

theorem readyFive1027 : Ready5 catalogue pc1027 :=
  Cover.ready5 (c := witnessFive1027) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1029 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 5, 3, 4, 7, 2],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hitFive1029 : Blocked catalogue pc1029 :=
  Cover.sound (c := witnessFive1029) (by decide +kernel)

theorem readyFive1029 : Ready5 catalogue pc1029 :=
  Cover.ready5 (c := witnessFive1029) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1030 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 5, 3, 4, 7, 2],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hitFive1030 : Blocked catalogue pc1030 :=
  Cover.sound (c := witnessFive1030) (by decide +kernel)

theorem readyFive1030 : Ready5 catalogue pc1030 :=
  Cover.ready5 (c := witnessFive1030) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1035 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 5, 3, 4, 7, 2],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hitFive1035 : Blocked catalogue pc1035 :=
  Cover.sound (c := witnessFive1035) (by decide +kernel)

theorem readyFive1035 : Ready5 catalogue pc1035 :=
  Cover.ready5 (c := witnessFive1035) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1037 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 5, 3, 4, 7, 2],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hitFive1037 : Blocked catalogue pc1037 :=
  Cover.sound (c := witnessFive1037) (by decide +kernel)

theorem readyFive1037 : Ready5 catalogue pc1037 :=
  Cover.ready5 (c := witnessFive1037) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

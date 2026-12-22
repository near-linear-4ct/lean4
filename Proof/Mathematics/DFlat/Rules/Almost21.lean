import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive1099 : Cover := (.leaf 3444 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 10, 9, 8, 6, 1, 11, 2, 4, 3],[[7, 14, 15, 16, 17, 18, 8], [5, 15, 13, 7, 6], [3, 16, 13, 14, 5, 4], [2, 19, 17, 13, 15, 3], [16, 19, 21, 22, 20, 18, 13], [8, 13, 17, 20, 10, 9], [1, 21, 17, 16, 2], [10, 18, 17, 22, 11], [0, 12, 22, 17, 19, 1], [11, 20, 17, 21, 12]]⟩)

theorem hitFive1099 : Blocked catalogue pc1099 :=
  Cover.sound (c := witnessFive1099) (by decide +kernel)

theorem readyFive1099 : Ready5 catalogue pc1099 :=
  Cover.ready5 (c := witnessFive1099) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1107 : Cover := (.split 1 (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 2, 3, 6, 11],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩) (.leaf 3210 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 8, 2, 9, 10, 4, 11, 1],[[1, 18, 17, 15, 14, 21, 0], [9, 19, 21, 13, 15, 20, 16], [6, 20, 14, 13, 17, 5], [8, 9, 14, 20, 7], [4, 5, 15, 13, 18, 3], [2, 3, 17, 13, 1], [10, 11, 21, 14, 9], [7, 16, 14, 15, 6], [0, 13, 14, 19, 11, 12]]⟩))

theorem hitFive1107 : Blocked catalogue pc1107 :=
  Cover.sound (c := witnessFive1107) (by decide +kernel)

theorem readyFive1107 : Ready5 catalogue pc1107 :=
  Cover.ready5 (c := witnessFive1107) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1115 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 1, 4, 6, 11],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hitFive1115 : Blocked catalogue pc1115 :=
  Cover.sound (c := witnessFive1115) (by decide +kernel)

theorem readyFive1115 : Ready5 catalogue pc1115 :=
  Cover.ready5 (c := witnessFive1115) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1119 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 5, 4, 7, 12],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hitFive1119 : Blocked catalogue pc1119 :=
  Cover.sound (c := witnessFive1119) (by decide +kernel)

theorem readyFive1119 : Ready5 catalogue pc1119 :=
  Cover.ready5 (c := witnessFive1119) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1121 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 1, 5, 7, 12],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hitFive1121 : Blocked catalogue pc1121 :=
  Cover.sound (c := witnessFive1121) (by decide +kernel)

theorem readyFive1121 : Ready5 catalogue pc1121 :=
  Cover.ready5 (c := witnessFive1121) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1122 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 1, 5, 7, 12],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hitFive1122 : Blocked catalogue pc1122 :=
  Cover.sound (c := witnessFive1122) (by decide +kernel)

theorem readyFive1122 : Ready5 catalogue pc1122 :=
  Cover.ready5 (c := witnessFive1122) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1127 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 5, 4, 7, 12],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hitFive1127 : Blocked catalogue pc1127 :=
  Cover.sound (c := witnessFive1127) (by decide +kernel)

theorem readyFive1127 : Ready5 catalogue pc1127 :=
  Cover.ready5 (c := witnessFive1127) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1129 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 5, 4, 7, 12],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hitFive1129 : Blocked catalogue pc1129 :=
  Cover.sound (c := witnessFive1129) (by decide +kernel)

theorem readyFive1129 : Ready5 catalogue pc1129 :=
  Cover.ready5 (c := witnessFive1129) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

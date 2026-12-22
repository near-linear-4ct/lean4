import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive122 : Cover := (.split 1 (.split 2 (.split 7 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)) (.split 7 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 7, 8, 6],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 3, 2, 4, 1],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))) (.split 2 (.split 7 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 7, 6, 4],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)) (.split 7 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 7, 8, 6],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 7, 8, 6],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))))

theorem hitFive122 : Blocked catalogue pc122 :=
  Cover.sound (c := witnessFive122) (by decide +kernel)

theorem readyFive122 : Ready5 catalogue pc122 :=
  Cover.ready5 (c := witnessFive122) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive125 : Cover := (.split 2 (.split 6 (.split 7 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)) (.split 7 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩))) (.split 6 (.split 7 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 7, 8, 6],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 3, 2, 4, 1],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)) (.split 7 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 3, 2, 4, 1],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 3, 2, 4, 1],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))))

theorem hitFive125 : Blocked catalogue pc125 :=
  Cover.sound (c := witnessFive125) (by decide +kernel)

theorem readyFive125 : Ready5 catalogue pc125 :=
  Cover.ready5 (c := witnessFive125) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive131 : Cover := (.split 1 (.split 6 (.split 7 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)) (.split 7 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩))) (.split 6 (.split 7 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 7, 6, 4],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)) (.split 7 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))))

theorem hitFive131 : Blocked catalogue pc131 :=
  Cover.sound (c := witnessFive131) (by decide +kernel)

theorem readyFive131 : Ready5 catalogue pc131 :=
  Cover.ready5 (c := witnessFive131) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive138 : Cover := (.split 7 (.leaf 2 ⟨[0, 0, 5, 0, 0, 0, 0, 0, 7, 2, 4, 6, 8, 3, 1],[[6, 10, 11, 12, 5], [7, 13, 14, 10, 6], [11, 8, 6, 9, 14, 2], [3, 12, 8, 10, 2], [4, 5, 8, 11, 3], [1, 14, 9, 7, 0], [2, 10, 9, 13, 1]]⟩) (.leaf 5 ⟨[0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 3, 2, 1, 8, 7, 6],[[11, 12, 7, 15, 14, 3], [5, 6, 12, 11, 4], [4, 10, 12, 9, 3], [7, 9, 11, 10, 6], [1, 14, 15, 8, 0], [2, 3, 9, 15, 13, 1], [8, 13, 14, 9, 7]]⟩))

theorem hitFive138 : Blocked catalogue pc138 :=
  Cover.sound (c := witnessFive138) (by decide +kernel)

theorem readyFive138 : Ready5 catalogue pc138 :=
  Cover.ready5 (c := witnessFive138) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive139 : Cover := (.split 7 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩))

theorem hitFive139 : Blocked catalogue pc139 :=
  Cover.sound (c := witnessFive139) (by decide +kernel)

theorem readyFive139 : Ready5 catalogue pc139 :=
  Cover.ready5 (c := witnessFive139) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive143 : Cover := (.split 1 (.split 2 (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)) (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 7, 8, 6],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 3, 2, 4, 1],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))) (.split 2 (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 7, 6, 4],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)) (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 7, 8, 6],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 8, 6, 4, 7],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))))

theorem hitFive143 : Blocked catalogue pc143 :=
  Cover.sound (c := witnessFive143) (by decide +kernel)

theorem readyFive143 : Ready5 catalogue pc143 :=
  Cover.ready5 (c := witnessFive143) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive150 : Cover := (.split 2 (.leaf 2 ⟨[0, 0, 5, 0, 0, 0, 0, 0, 7, 2, 4, 6, 8, 3, 1],[[6, 10, 11, 12, 5], [7, 13, 14, 10, 6], [11, 8, 6, 9, 14, 2], [3, 12, 8, 10, 2], [4, 5, 8, 11, 3], [1, 14, 9, 7, 0], [2, 10, 9, 13, 1]]⟩) (.leaf 5 ⟨[0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 8, 7, 6, 3, 2, 1],[[3, 14, 15, 7, 12, 11], [4, 11, 12, 6, 5], [3, 9, 12, 10, 4], [6, 10, 11, 9, 7], [0, 8, 15, 14, 1], [1, 13, 15, 9, 3, 2], [7, 9, 14, 13, 8]]⟩))

theorem hitFive150 : Blocked catalogue pc150 :=
  Cover.sound (c := witnessFive150) (by decide +kernel)

theorem readyFive150 : Ready5 catalogue pc150 :=
  Cover.ready5 (c := witnessFive150) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive151 : Cover := (.split 2 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 7, 8, 6],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩))

theorem hitFive151 : Blocked catalogue pc151 :=
  Cover.sound (c := witnessFive151) (by decide +kernel)

theorem readyFive151 : Ready5 catalogue pc151 :=
  Cover.ready5 (c := witnessFive151) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

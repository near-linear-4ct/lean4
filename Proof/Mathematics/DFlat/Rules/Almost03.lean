import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive156 : Cover := (.split 1 (.leaf 2 ⟨[0, 0, 5, 0, 0, 0, 0, 0, 7, 2, 4, 6, 8, 3, 1],[[6, 10, 11, 12, 5], [7, 13, 14, 10, 6], [11, 8, 6, 9, 14, 2], [3, 12, 8, 10, 2], [4, 5, 8, 11, 3], [1, 14, 9, 7, 0], [2, 10, 9, 13, 1]]⟩) (.leaf 5 ⟨[0, 0, 0, 5, 0, 0, 0, 0, 0, 4, 8, 6, 7, 3, 1, 2],[[11, 12, 7, 15, 14, 3], [5, 6, 12, 11, 4], [4, 10, 12, 9, 3], [7, 9, 11, 10, 6], [1, 14, 15, 8, 0], [2, 3, 9, 15, 13, 1], [8, 13, 14, 9, 7]]⟩))

theorem hitFive156 : Blocked catalogue pc156 :=
  Cover.sound (c := witnessFive156) (by decide +kernel)

theorem readyFive156 : Ready5 catalogue pc156 :=
  Cover.ready5 (c := witnessFive156) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive157 : Cover := (.split 1 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 7, 4, 1, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 7, 6, 4],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩))

theorem hitFive157 : Blocked catalogue pc157 :=
  Cover.sound (c := witnessFive157) (by decide +kernel)

theorem readyFive157 : Ready5 catalogue pc157 :=
  Cover.ready5 (c := witnessFive157) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive159 : Cover := (.split 6 (.leaf 2 ⟨[0, 0, 5, 0, 0, 0, 0, 0, 7, 2, 4, 6, 8, 3, 1],[[6, 10, 11, 12, 5], [7, 13, 14, 10, 6], [11, 8, 6, 9, 14, 2], [3, 12, 8, 10, 2], [4, 5, 8, 11, 3], [1, 14, 9, 7, 0], [2, 10, 9, 13, 1]]⟩) (.leaf 5 ⟨[0, 0, 0, 5, 0, 0, 0, 0, 0, 4, 3, 1, 2, 8, 6, 7],[[3, 14, 15, 7, 12, 11], [4, 11, 12, 6, 5], [3, 9, 12, 10, 4], [6, 10, 11, 9, 7], [0, 8, 15, 14, 1], [1, 13, 15, 9, 3, 2], [7, 9, 14, 13, 8]]⟩))

theorem hitFive159 : Blocked catalogue pc159 :=
  Cover.sound (c := witnessFive159) (by decide +kernel)

theorem readyFive159 : Ready5 catalogue pc159 :=
  Cover.ready5 (c := witnessFive159) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive160 : Cover := (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 7, 4, 1, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 7, 4, 1, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩))

theorem hitFive160 : Blocked catalogue pc160 :=
  Cover.sound (c := witnessFive160) (by decide +kernel)

theorem readyFive160 : Ready5 catalogue pc160 :=
  Cover.ready5 (c := witnessFive160) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive180 : Cover := (.split 8 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 9, 6, 7, 8],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 12 ⟨[0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 4, 3, 2, 6, 1, 8, 9, 7],[[13, 17, 8, 12, 14, 4], [5, 14, 12, 7, 6], [7, 11, 14, 10, 8], [3, 16, 15, 17, 10, 4], [4, 10, 12, 11, 5], [0, 9, 17, 13, 16, 1], [1, 15, 13, 3, 2], [8, 10, 13, 15, 9]]⟩))

theorem hitFive180 : Blocked catalogue pc180 :=
  Cover.sound (c := witnessFive180) (by decide +kernel)

theorem readyFive180 : Ready5 catalogue pc180 :=
  Cover.ready5 (c := witnessFive180) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive188 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 8, 5, 6, 7],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hitFive188 : Blocked catalogue pc188 :=
  Cover.sound (c := witnessFive188) (by decide +kernel)

theorem readyFive188 : Ready5 catalogue pc188 :=
  Cover.ready5 (c := witnessFive188) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive192 : Cover := (.split 7 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 9, 6, 7, 8],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 13 ⟨[0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 2, 7, 1, 4, 6, 9, 8, 3],[[2, 17, 12, 13, 1], [1, 13, 14, 16, 9, 0], [5, 13, 10, 17, 4], [10, 12, 5, 14, 11, 1], [6, 15, 16, 11, 13, 5], [7, 8, 16, 14, 6], [9, 11, 14, 15, 8], [3, 4, 12, 10, 2]]⟩))

theorem hitFive192 : Blocked catalogue pc192 :=
  Cover.sound (c := witnessFive192) (by decide +kernel)

theorem readyFive192 : Ready5 catalogue pc192 :=
  Cover.ready5 (c := witnessFive192) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive194 : Cover := (.split 2 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 9, 6, 7, 8],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 9, 6, 7, 8],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive194 : Blocked catalogue pc194 :=
  Cover.sound (c := witnessFive194) (by decide +kernel)

theorem readyFive194 : Ready5 catalogue pc194 :=
  Cover.ready5 (c := witnessFive194) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

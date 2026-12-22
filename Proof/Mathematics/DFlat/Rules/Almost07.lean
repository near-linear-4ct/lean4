import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive338 : Cover := (.split 2 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 19 ⟨[0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 8, 3, 4, 1, 2, 10, 5, 7],[[3, 16, 18, 17, 4], [7, 13, 14, 15, 8], [5, 14, 12, 7, 6], [4, 17, 15, 12, 13, 5], [8, 12, 14, 17, 10, 9], [1, 18, 11, 3, 2], [11, 18, 10, 15, 14, 4], [0, 10, 17, 11, 16, 1]]⟩))

theorem hitFive338 : Blocked catalogue pc338 :=
  Cover.sound (c := witnessFive338) (by decide +kernel)

theorem readyFive338 : Ready5 catalogue pc338 :=
  Cover.ready5 (c := witnessFive338) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive339 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hitFive339 : Blocked catalogue pc339 :=
  Cover.sound (c := witnessFive339) (by decide +kernel)

theorem readyFive339 : Ready5 catalogue pc339 :=
  Cover.ready5 (c := witnessFive339) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive348 : Cover := (.split 10 (.leaf 10 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5, 1, 4, 2, 10, 7, 8],[[11, 13, 8, 16, 15, 3], [4, 5, 12, 13, 10, 3], [6, 7, 13, 11, 5], [8, 10, 11, 12, 7], [1, 15, 16, 9, 0], [2, 3, 10, 16, 14, 1], [9, 14, 15, 10, 8]]⟩) (.leaf 2823 ⟨[0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 9, 8, 5, 2, 10, 7, 1, 4],[[1, 15, 12, 3, 2], [11, 15, 16, 13, 3], [12, 16, 8, 17, 14, 3], [3, 13, 17, 18, 4], [0, 10, 16, 12, 11, 1], [8, 13, 12, 15, 10, 9], [6, 18, 14, 13, 8, 7], [4, 14, 17, 6, 5]]⟩))

theorem hitFive348 : Blocked catalogue pc348 :=
  Cover.sound (c := witnessFive348) (by decide +kernel)

theorem readyFive348 : Ready5 catalogue pc348 :=
  Cover.ready5 (c := witnessFive348) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive352 : Cover := (.split 4 (.leaf 10 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5, 1, 4, 2, 10, 7, 8],[[11, 13, 8, 16, 15, 3], [4, 5, 12, 13, 10, 3], [6, 7, 13, 11, 5], [8, 10, 11, 12, 7], [1, 15, 16, 9, 0], [2, 3, 10, 16, 14, 1], [9, 14, 15, 10, 8]]⟩) (.leaf 2823 ⟨[0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 3, 2, 5, 8, 4, 1, 7, 10],[[2, 3, 12, 15, 1], [3, 13, 16, 15, 11], [3, 14, 17, 8, 16, 12], [4, 18, 17, 13, 3], [1, 11, 12, 16, 10, 0], [9, 10, 15, 12, 13, 8], [7, 8, 13, 14, 18, 6], [5, 6, 17, 14, 4]]⟩))

theorem hitFive352 : Blocked catalogue pc352 :=
  Cover.sound (c := witnessFive352) (by decide +kernel)

theorem readyFive352 : Ready5 catalogue pc352 :=
  Cover.ready5 (c := witnessFive352) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive354 : Cover := (.leaf 10 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5, 1, 4, 2, 10, 7, 8],[[11, 13, 8, 16, 15, 3], [4, 5, 12, 13, 10, 3], [6, 7, 13, 11, 5], [8, 10, 11, 12, 7], [1, 15, 16, 9, 0], [2, 3, 10, 16, 14, 1], [9, 14, 15, 10, 8]]⟩)

theorem hitFive354 : Blocked catalogue pc354 :=
  Cover.sound (c := witnessFive354) (by decide +kernel)

theorem readyFive354 : Ready5 catalogue pc354 :=
  Cover.ready5 (c := witnessFive354) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive355 : Cover := (.leaf 10 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5, 1, 4, 2, 10, 7, 8],[[11, 13, 8, 16, 15, 3], [4, 5, 12, 13, 10, 3], [6, 7, 13, 11, 5], [8, 10, 11, 12, 7], [1, 15, 16, 9, 0], [2, 3, 10, 16, 14, 1], [9, 14, 15, 10, 8]]⟩)

theorem hitFive355 : Blocked catalogue pc355 :=
  Cover.sound (c := witnessFive355) (by decide +kernel)

theorem readyFive355 : Ready5 catalogue pc355 :=
  Cover.ready5 (c := witnessFive355) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive372 : Cover := (.split 9 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 8, 6, 10, 9],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 22 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 7, 6, 8, 10, 4, 9, 1, 2, 3],[[4, 13, 12, 15, 6, 5], [10, 15, 11, 13, 16, 14], [3, 16, 12, 11, 4], [0, 10, 12, 16, 1], [11, 12, 10, 17, 18, 6], [1, 14, 12, 13, 3, 2], [9, 19, 18, 15, 10], [6, 15, 17, 19, 7], [7, 18, 17, 9, 8]]⟩))

theorem hitFive372 : Blocked catalogue pc372 :=
  Cover.sound (c := witnessFive372) (by decide +kernel)

theorem readyFive372 : Ready5 catalogue pc372 :=
  Cover.ready5 (c := witnessFive372) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive380 : Cover := (.split 10 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive380 : Blocked catalogue pc380 :=
  Cover.sound (c := witnessFive380) (by decide +kernel)

theorem readyFive380 : Ready5 catalogue pc380 :=
  Cover.ready5 (c := witnessFive380) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

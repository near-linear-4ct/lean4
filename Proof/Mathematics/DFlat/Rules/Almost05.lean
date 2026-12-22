import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive242 : Cover := (.split 2 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 8, 7, 10, 9],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive242 : Blocked catalogue pc242 :=
  Cover.sound (c := witnessFive242) (by decide +kernel)

theorem readyFive242 : Ready5 catalogue pc242 :=
  Cover.ready5 (c := witnessFive242) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive243 : Cover := (.split 8 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive243 : Blocked catalogue pc243 :=
  Cover.sound (c := witnessFive243) (by decide +kernel)

theorem readyFive243 : Ready5 catalogue pc243 :=
  Cover.ready5 (c := witnessFive243) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive268 : Cover := (.split 9 (.leaf 5 ⟨[0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 3, 2, 1, 9, 6, 7],[[3, 14, 15, 7, 12, 11], [4, 11, 12, 6, 5], [3, 9, 12, 10, 4], [6, 10, 11, 9, 7], [0, 8, 15, 14, 1], [1, 13, 15, 9, 3, 2], [7, 9, 14, 13, 8]]⟩) (.leaf 2822 ⟨[0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 8, 7, 4, 1, 9, 6, 2, 3],[[2, 3, 11, 14, 1], [3, 12, 15, 14, 10], [3, 13, 16, 7, 15, 11], [4, 17, 16, 12, 3], [1, 10, 11, 15, 9, 0], [8, 9, 14, 11, 12, 7], [7, 12, 13, 17, 6], [5, 6, 16, 13, 4]]⟩))

theorem hitFive268 : Blocked catalogue pc268 :=
  Cover.sound (c := witnessFive268) (by decide +kernel)

theorem readyFive268 : Ready5 catalogue pc268 :=
  Cover.ready5 (c := witnessFive268) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive272 : Cover := (.split 2 (.leaf 5 ⟨[0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 3, 2, 1, 9, 6, 7],[[3, 14, 15, 7, 12, 11], [4, 11, 12, 6, 5], [3, 9, 12, 10, 4], [6, 10, 11, 9, 7], [0, 8, 15, 14, 1], [1, 13, 15, 9, 3, 2], [7, 9, 14, 13, 8]]⟩) (.leaf 10 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 6, 9, 7, 3, 2, 1],[[11, 13, 8, 16, 15, 3], [4, 5, 12, 13, 10, 3], [6, 7, 13, 11, 5], [8, 10, 11, 12, 7], [1, 15, 16, 9, 0], [2, 3, 10, 16, 14, 1], [9, 14, 15, 10, 8]]⟩))

theorem hitFive272 : Blocked catalogue pc272 :=
  Cover.sound (c := witnessFive272) (by decide +kernel)

theorem readyFive272 : Ready5 catalogue pc272 :=
  Cover.ready5 (c := witnessFive272) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive274 : Cover := (.leaf 5 ⟨[0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 3, 2, 1, 9, 6, 7],[[3, 14, 15, 7, 12, 11], [4, 11, 12, 6, 5], [3, 9, 12, 10, 4], [6, 10, 11, 9, 7], [0, 8, 15, 14, 1], [1, 13, 15, 9, 3, 2], [7, 9, 14, 13, 8]]⟩)

theorem hitFive274 : Blocked catalogue pc274 :=
  Cover.sound (c := witnessFive274) (by decide +kernel)

theorem readyFive274 : Ready5 catalogue pc274 :=
  Cover.ready5 (c := witnessFive274) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive275 : Cover := (.split 1 (.leaf 5 ⟨[0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 3, 2, 1, 9, 6, 7],[[3, 14, 15, 7, 12, 11], [4, 11, 12, 6, 5], [3, 9, 12, 10, 4], [6, 10, 11, 9, 7], [0, 8, 15, 14, 1], [1, 13, 15, 9, 3, 2], [7, 9, 14, 13, 8]]⟩) (.leaf 11 ⟨[0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 3, 1, 9, 4, 7, 2, 6],[[1, 15, 11, 9, 0], [8, 9, 10, 15, 13, 7], [5, 6, 14, 16, 4], [2, 16, 14, 7, 11, 15], [7, 13, 16, 12, 6], [2, 13, 11, 10, 1], [3, 4, 12, 14, 13, 2]]⟩))

theorem hitFive275 : Blocked catalogue pc275 :=
  Cover.sound (c := witnessFive275) (by decide +kernel)

theorem readyFive275 : Ready5 catalogue pc275 :=
  Cover.ready5 (c := witnessFive275) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive284 : Cover := (.split 3 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 20 ⟨[0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 8, 3, 5, 7, 1, 10, 4, 2],[[7, 13, 14, 16, 6], [1, 18, 15, 17, 10, 0], [14, 11, 7, 15, 18, 2], [3, 4, 16, 11, 13, 2], [8, 17, 12, 18, 13, 7], [5, 6, 11, 14, 4], [9, 10, 12, 15, 8], [2, 13, 15, 12, 1]]⟩))

theorem hitFive284 : Blocked catalogue pc284 :=
  Cover.sound (c := witnessFive284) (by decide +kernel)

theorem readyFive284 : Ready5 catalogue pc284 :=
  Cover.ready5 (c := witnessFive284) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive288 : Cover := (.split 10 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive288 : Blocked catalogue pc288 :=
  Cover.sound (c := witnessFive288) (by decide +kernel)

theorem readyFive288 : Ready5 catalogue pc288 :=
  Cover.ready5 (c := witnessFive288) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

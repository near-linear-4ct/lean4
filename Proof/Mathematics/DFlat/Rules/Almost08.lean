import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive388 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 7, 5, 9, 8],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hitFive388 : Blocked catalogue pc388 :=
  Cover.sound (c := witnessFive388) (by decide +kernel)

theorem readyFive388 : Ready5 catalogue pc388 :=
  Cover.ready5 (c := witnessFive388) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive392 : Cover := (.split 8 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 8, 6, 10, 9],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 17 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 8, 9, 7, 4, 6, 3, 2, 1],[[1, 12, 15, 13, 3, 2], [0, 10, 15, 11, 1], [3, 11, 15, 14, 5, 4], [13, 15, 9, 18, 17, 5], [9, 14, 13, 11, 12, 10], [6, 17, 18, 8, 7], [5, 14, 18, 16, 6], [8, 16, 17, 14, 9]]⟩))

theorem hitFive392 : Blocked catalogue pc392 :=
  Cover.sound (c := witnessFive392) (by decide +kernel)

theorem readyFive392 : Ready5 catalogue pc392 :=
  Cover.ready5 (c := witnessFive392) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive394 : Cover := (.split 2 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 8, 6, 10, 9],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 8, 6, 10, 9],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive394 : Blocked catalogue pc394 :=
  Cover.sound (c := witnessFive394) (by decide +kernel)

theorem readyFive394 : Ready5 catalogue pc394 :=
  Cover.ready5 (c := witnessFive394) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive395 : Cover := (.split 1 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 8, 6, 10, 9],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 8, 6, 10, 9],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive395 : Blocked catalogue pc395 :=
  Cover.sound (c := witnessFive395) (by decide +kernel)

theorem readyFive395 : Ready5 catalogue pc395 :=
  Cover.ready5 (c := witnessFive395) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive400 : Cover := (.split 3 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 9, 7, 11, 10],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive400 : Blocked catalogue pc400 :=
  Cover.sound (c := witnessFive400) (by decide +kernel)

theorem readyFive400 : Ready5 catalogue pc400 :=
  Cover.ready5 (c := witnessFive400) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive402 : Cover := (.split 9 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive402 : Blocked catalogue pc402 :=
  Cover.sound (c := witnessFive402) (by decide +kernel)

theorem readyFive402 : Ready5 catalogue pc402 :=
  Cover.ready5 (c := witnessFive402) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive403 : Cover := (.split 2 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 9, 7, 11, 10],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive403 : Blocked catalogue pc403 :=
  Cover.sound (c := witnessFive403) (by decide +kernel)

theorem readyFive403 : Ready5 catalogue pc403 :=
  Cover.ready5 (c := witnessFive403) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive412 : Cover := (.split 10 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 9, 7, 11, 10],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 29 ⟨[0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 8, 7, 10, 9, 11, 1, 2, 4],[[2, 19, 18, 9, 13, 14], [7, 16, 14, 12, 9, 8], [12, 13, 16, 15, 17, 2], [4, 17, 14, 16, 6, 5], [6, 15, 14, 13, 7], [2, 14, 15, 4, 3], [9, 12, 19, 20, 11, 10], [1, 20, 18, 12, 2], [0, 11, 18, 19, 1]]⟩))

theorem hitFive412 : Blocked catalogue pc412 :=
  Cover.sound (c := witnessFive412) (by decide +kernel)

theorem readyFive412 : Ready5 catalogue pc412 :=
  Cover.ready5 (c := witnessFive412) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

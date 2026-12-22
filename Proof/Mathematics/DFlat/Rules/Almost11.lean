import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive492 : Cover := (.split 4 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 3, 1, 5, 4],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 12, 8, 10, 11],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive492 : Blocked catalogue pc492 :=
  Cover.sound (c := witnessFive492) (by decide +kernel)

theorem readyFive492 : Ready5 catalogue pc492 :=
  Cover.ready5 (c := witnessFive492) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive496 : Cover := (.split 11 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 3, 1, 5, 4],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 3, 1, 5, 4],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive496 : Blocked catalogue pc496 :=
  Cover.sound (c := witnessFive496) (by decide +kernel)

theorem readyFive496 : Ready5 catalogue pc496 :=
  Cover.ready5 (c := witnessFive496) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive498 : Cover := (.split 10 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 3, 1, 5, 4],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 3, 1, 5, 4],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive498 : Blocked catalogue pc498 :=
  Cover.sound (c := witnessFive498) (by decide +kernel)

theorem readyFive498 : Ready5 catalogue pc498 :=
  Cover.ready5 (c := witnessFive498) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive499 : Cover := (.split 3 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 3, 1, 5, 4],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 12, 8, 10, 11],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive499 : Blocked catalogue pc499 :=
  Cover.sound (c := witnessFive499) (by decide +kernel)

theorem readyFive499 : Ready5 catalogue pc499 :=
  Cover.ready5 (c := witnessFive499) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive531 : Cover := (.split 7 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 8, 3, 1, 4, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 8, 3, 1, 4, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩))

theorem hitFive531 : Blocked catalogue pc531 :=
  Cover.sound (c := witnessFive531) (by decide +kernel)

theorem readyFive531 : Ready5 catalogue pc531 :=
  Cover.ready5 (c := witnessFive531) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive547 : Cover := (.split 7 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 6, 2, 1, 4, 3],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 6, 2, 1, 4, 3],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩))

theorem hitFive547 : Blocked catalogue pc547 :=
  Cover.sound (c := witnessFive547) (by decide +kernel)

theorem readyFive547 : Ready5 catalogue pc547 :=
  Cover.ready5 (c := witnessFive547) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive555 : Cover := (.leaf 41 ⟨[0, 0, 0, 0, 5, 0, 0, 0, 0, 7, 8, 9, 2, 6, 4, 1],[[5, 11, 10, 14, 4], [8, 14, 9, 11, 7], [6, 7, 10, 9, 5], [2, 13, 14, 15, 1], [3, 4, 14, 12, 2], [9, 10, 8, 15, 12, 13, 4], [1, 12, 14, 8, 0]]⟩)

theorem hitFive555 : Blocked catalogue pc555 :=
  Cover.sound (c := witnessFive555) (by decide +kernel)

theorem readyFive555 : Ready5 catalogue pc555 :=
  Cover.ready5 (c := witnessFive555) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive559 : Cover := (.leaf 41 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 6, 3, 8, 1, 4, 7],[[5, 11, 10, 14, 4], [8, 14, 9, 11, 7], [6, 7, 10, 9, 5], [2, 13, 14, 15, 1], [3, 4, 14, 12, 2], [9, 10, 8, 15, 12, 13, 4], [1, 12, 14, 8, 0]]⟩)

theorem hitFive559 : Blocked catalogue pc559 :=
  Cover.sound (c := witnessFive559) (by decide +kernel)

theorem readyFive559 : Ready5 catalogue pc559 :=
  Cover.ready5 (c := witnessFive559) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

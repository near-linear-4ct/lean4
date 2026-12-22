import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive460 : Cover := (.split 10 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive460 : Blocked catalogue pc460 :=
  Cover.sound (c := witnessFive460) (by decide +kernel)

theorem readyFive460 : Ready5 catalogue pc460 :=
  Cover.ready5 (c := witnessFive460) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive464 : Cover := (.split 9 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive464 : Blocked catalogue pc464 :=
  Cover.sound (c := witnessFive464) (by decide +kernel)

theorem readyFive464 : Ready5 catalogue pc464 :=
  Cover.ready5 (c := witnessFive464) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive466 : Cover := (.split 3 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 11, 7, 9, 10],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive466 : Blocked catalogue pc466 :=
  Cover.sound (c := witnessFive466) (by decide +kernel)

theorem readyFive466 : Ready5 catalogue pc466 :=
  Cover.ready5 (c := witnessFive466) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive467 : Cover := (.split 2 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 11, 7, 9, 10],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive467 : Blocked catalogue pc467 :=
  Cover.sound (c := witnessFive467) (by decide +kernel)

theorem readyFive467 : Ready5 catalogue pc467 :=
  Cover.ready5 (c := witnessFive467) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive476 : Cover := (.split 10 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 11, 7, 9, 10],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 29 ⟨[0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 8, 7, 10, 9, 11, 1, 2, 4],[[14, 13, 9, 18, 19, 2], [8, 9, 12, 14, 16, 7], [2, 17, 15, 16, 13, 12], [5, 6, 16, 14, 17, 4], [7, 13, 14, 15, 6], [3, 4, 15, 14, 2], [10, 11, 20, 19, 12, 9], [2, 12, 18, 20, 1], [1, 19, 18, 11, 0]]⟩))

theorem hitFive476 : Blocked catalogue pc476 :=
  Cover.sound (c := witnessFive476) (by decide +kernel)

theorem readyFive476 : Ready5 catalogue pc476 :=
  Cover.ready5 (c := witnessFive476) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive480 : Cover := (.split 9 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 11, 7, 9, 10],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 26 ⟨[0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 1, 10, 9, 7, 5, 4, 2],[[8, 9, 17, 16, 15, 7], [10, 11, 18, 19, 17, 9], [4, 5, 15, 16, 3], [6, 7, 12, 16, 14, 5], [3, 14, 15, 12, 17, 2], [16, 12, 9, 13, 19, 2], [1, 19, 13, 11, 0], [2, 17, 13, 18, 1]]⟩))

theorem hitFive480 : Blocked catalogue pc480 :=
  Cover.sound (c := witnessFive480) (by decide +kernel)

theorem readyFive480 : Ready5 catalogue pc480 :=
  Cover.ready5 (c := witnessFive480) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive482 : Cover := (.split 4 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 11, 7, 9, 10],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 11, 7, 9, 10],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive482 : Blocked catalogue pc482 :=
  Cover.sound (c := witnessFive482) (by decide +kernel)

theorem readyFive482 : Ready5 catalogue pc482 :=
  Cover.ready5 (c := witnessFive482) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive483 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 11, 7, 9, 10],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hitFive483 : Blocked catalogue pc483 :=
  Cover.sound (c := witnessFive483) (by decide +kernel)

theorem readyFive483 : Ready5 catalogue pc483 :=
  Cover.ready5 (c := witnessFive483) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

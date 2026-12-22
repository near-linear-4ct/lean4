import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive416 : Cover := (.split 4 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 9, 7, 11, 10],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 9, 7, 11, 10],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive416 : Blocked catalogue pc416 :=
  Cover.sound (c := witnessFive416) (by decide +kernel)

theorem readyFive416 : Ready5 catalogue pc416 :=
  Cover.ready5 (c := witnessFive416) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive418 : Cover := (.split 9 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 9, 7, 11, 10],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 26 ⟨[0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 1, 10, 9, 7, 5, 4, 2],[[7, 15, 16, 17, 9, 8], [9, 17, 19, 18, 11, 10], [3, 16, 15, 5, 4], [5, 14, 16, 12, 7, 6], [2, 17, 12, 15, 14, 3], [2, 19, 13, 9, 12, 16], [0, 11, 13, 19, 1], [1, 18, 13, 17, 2]]⟩))

theorem hitFive418 : Blocked catalogue pc418 :=
  Cover.sound (c := witnessFive418) (by decide +kernel)

theorem readyFive418 : Ready5 catalogue pc418 :=
  Cover.ready5 (c := witnessFive418) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive419 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 9, 7, 11, 10],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hitFive419 : Blocked catalogue pc419 :=
  Cover.sound (c := witnessFive419) (by decide +kernel)

theorem readyFive419 : Ready5 catalogue pc419 :=
  Cover.ready5 (c := witnessFive419) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive436 : Cover := (.split 9 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 10, 6, 8, 9],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 22 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 7, 6, 8, 10, 4, 9, 1, 2, 3],[[5, 6, 15, 12, 13, 4], [14, 16, 13, 11, 15, 10], [4, 11, 12, 16, 3], [1, 16, 12, 10, 0], [6, 18, 17, 10, 12, 11], [2, 3, 13, 12, 14, 1], [10, 15, 18, 19, 9], [7, 19, 17, 15, 6], [8, 9, 17, 18, 7]]⟩))

theorem hitFive436 : Blocked catalogue pc436 :=
  Cover.sound (c := witnessFive436) (by decide +kernel)

theorem readyFive436 : Ready5 catalogue pc436 :=
  Cover.ready5 (c := witnessFive436) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive444 : Cover := (.split 8 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 10, 6, 8, 9],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 17 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 8, 9, 7, 4, 6, 3, 2, 1],[[2, 3, 13, 15, 12, 1], [1, 11, 15, 10, 0], [4, 5, 14, 15, 11, 3], [5, 17, 18, 9, 15, 13], [10, 12, 11, 13, 14, 9], [7, 8, 18, 17, 6], [6, 16, 18, 14, 5], [9, 14, 17, 16, 8]]⟩))

theorem hitFive444 : Blocked catalogue pc444 :=
  Cover.sound (c := witnessFive444) (by decide +kernel)

theorem readyFive444 : Ready5 catalogue pc444 :=
  Cover.ready5 (c := witnessFive444) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive448 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 9, 5, 7, 8],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hitFive448 : Blocked catalogue pc448 :=
  Cover.sound (c := witnessFive448) (by decide +kernel)

theorem readyFive448 : Ready5 catalogue pc448 :=
  Cover.ready5 (c := witnessFive448) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive450 : Cover := (.split 2 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 10, 6, 8, 9],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 10, 6, 8, 9],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive450 : Blocked catalogue pc450 :=
  Cover.sound (c := witnessFive450) (by decide +kernel)

theorem readyFive450 : Ready5 catalogue pc450 :=
  Cover.ready5 (c := witnessFive450) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive451 : Cover := (.split 1 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 10, 6, 8, 9],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 10, 6, 8, 9],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive451 : Blocked catalogue pc451 :=
  Cover.sound (c := witnessFive451) (by decide +kernel)

theorem readyFive451 : Ready5 catalogue pc451 :=
  Cover.ready5 (c := witnessFive451) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

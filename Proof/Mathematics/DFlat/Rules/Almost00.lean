import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive30 : Cover := (.split 1 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 2, 6, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 6, 5, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩))

theorem hitFive30 : Blocked catalogue pc30 :=
  Cover.sound (c := witnessFive30) (by decide +kernel)

theorem readyFive30 : Ready5 catalogue pc30 :=
  Cover.ready5 (c := witnessFive30) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive33 : Cover := (.split 5 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 2, 6, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 2, 6, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩))

theorem hitFive33 : Blocked catalogue pc33 :=
  Cover.sound (c := witnessFive33) (by decide +kernel)

theorem readyFive33 : Ready5 catalogue pc33 :=
  Cover.ready5 (c := witnessFive33) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive44 : Cover := (.split 5 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 4, 6, 5],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 6, 5, 2, 4],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive44 : Blocked catalogue pc44 :=
  Cover.sound (c := witnessFive44) (by decide +kernel)

theorem readyFive44 : Ready5 catalogue pc44 :=
  Cover.ready5 (c := witnessFive44) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive48 : Cover := (.split 4 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 4, 6, 5],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 2, 4, 6, 5],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive48 : Blocked catalogue pc48 :=
  Cover.sound (c := witnessFive48) (by decide +kernel)

theorem readyFive48 : Ready5 catalogue pc48 :=
  Cover.ready5 (c := witnessFive48) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive50 : Cover := (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 3, 5, 4],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)

theorem hitFive50 : Blocked catalogue pc50 :=
  Cover.sound (c := witnessFive50) (by decide +kernel)

theorem readyFive50 : Ready5 catalogue pc50 :=
  Cover.ready5 (c := witnessFive50) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive58 : Cover := (.split 5 (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 3, 6, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 7, 6, 3, 5],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)) (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 3, 6, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 4 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 3, 5, 7],[[2, 9, 10, 4, 3], [1, 12, 11, 10, 8, 2], [4, 8, 9, 11, 5], [5, 10, 9, 12, 7, 6], [0, 7, 11, 9, 1]]⟩)))

theorem hitFive58 : Blocked catalogue pc58 :=
  Cover.sound (c := witnessFive58) (by decide +kernel)

theorem readyFive58 : Ready5 catalogue pc58 :=
  Cover.ready5 (c := witnessFive58) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive61 : Cover := (.split 1 (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 3, 6, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 7, 6, 3, 5],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)) (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 3, 5, 7, 6],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 7, 6, 3, 5],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)))

theorem hitFive61 : Blocked catalogue pc61 :=
  Cover.sound (c := witnessFive61) (by decide +kernel)

theorem readyFive61 : Ready5 catalogue pc61 :=
  Cover.ready5 (c := witnessFive61) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive67 : Cover := (.split 1 (.split 5 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 3, 6, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 3, 6, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)) (.split 5 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 3, 5, 6],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 3, 5, 7, 6],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)))

theorem hitFive67 : Blocked catalogue pc67 :=
  Cover.sound (c := witnessFive67) (by decide +kernel)

theorem readyFive67 : Ready5 catalogue pc67 :=
  Cover.ready5 (c := witnessFive67) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive75 : Cover := (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 3, 6, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)

theorem hitFive75 : Blocked catalogue pc75 :=
  Cover.sound (c := witnessFive75) (by decide +kernel)

theorem readyFive75 : Ready5 catalogue pc75 :=
  Cover.ready5 (c := witnessFive75) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive84 : Cover := (.split 5 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 5, 6, 4],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 2, 5, 6, 4],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive84 : Blocked catalogue pc84 :=
  Cover.sound (c := witnessFive84) (by decide +kernel)

theorem readyFive84 : Ready5 catalogue pc84 :=
  Cover.ready5 (c := witnessFive84) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive90 : Cover := (.split 1 (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 2, 6, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 3, 6, 7, 5],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)) (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 6, 5, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 3, 6, 7, 5],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)))

theorem hitFive90 : Blocked catalogue pc90 :=
  Cover.sound (c := witnessFive90) (by decide +kernel)

theorem readyFive90 : Ready5 catalogue pc90 :=
  Cover.ready5 (c := witnessFive90) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive93 : Cover := (.split 5 (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 2, 6, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 3, 6, 7, 5],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)) (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 2, 6, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 4 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 3, 5, 7],[[3, 4, 10, 9, 2], [2, 8, 10, 11, 12, 1], [5, 11, 9, 8, 4], [6, 7, 12, 9, 10, 5], [1, 9, 11, 7, 0]]⟩)))

theorem hitFive93 : Blocked catalogue pc93 :=
  Cover.sound (c := witnessFive93) (by decide +kernel)

theorem readyFive93 : Ready5 catalogue pc93 :=
  Cover.ready5 (c := witnessFive93) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive100 : Cover := (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 4, 5, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)

theorem hitFive100 : Blocked catalogue pc100 :=
  Cover.sound (c := witnessFive100) (by decide +kernel)

theorem readyFive100 : Ready5 catalogue pc100 :=
  Cover.ready5 (c := witnessFive100) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive102 : Cover := (.split 4 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 5, 6, 4],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 6, 4, 2, 5],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive102 : Blocked catalogue pc102 :=
  Cover.sound (c := witnessFive102) (by decide +kernel)

theorem readyFive102 : Ready5 catalogue pc102 :=
  Cover.ready5 (c := witnessFive102) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive107 : Cover := (.split 1 (.split 5 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 2, 6, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 2, 6, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)) (.split 5 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 6, 5, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 7, 5, 3, 6],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)))

theorem hitFive107 : Blocked catalogue pc107 :=
  Cover.sound (c := witnessFive107) (by decide +kernel)

theorem readyFive107 : Ready5 catalogue pc107 :=
  Cover.ready5 (c := witnessFive107) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive115 : Cover := (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 2, 6, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)

theorem hitFive115 : Blocked catalogue pc115 :=
  Cover.sound (c := witnessFive115) (by decide +kernel)

theorem readyFive115 : Ready5 catalogue pc115 :=
  Cover.ready5 (c := witnessFive115) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

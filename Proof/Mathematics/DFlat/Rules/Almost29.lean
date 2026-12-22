import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive1421 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 11, 7, 9],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1421 : Blocked catalogue pc1421 :=
  Cover.sound (c := witnessFive1421) (by decide +kernel)

theorem readyFive1421 : Ready5 catalogue pc1421 :=
  Cover.ready5 (c := witnessFive1421) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1422 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 11, 7, 9],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1422 : Blocked catalogue pc1422 :=
  Cover.sound (c := witnessFive1422) (by decide +kernel)

theorem readyFive1422 : Ready5 catalogue pc1422 :=
  Cover.ready5 (c := witnessFive1422) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1427 : Cover := (.leaf 47 ⟨[0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 11, 5, 10, 1, 2, 7, 9],[[6, 15, 12, 8, 7], [5, 13, 14, 15, 6], [8, 10, 15, 16, 9], [3, 14, 11, 5, 4], [1, 15, 11, 13, 3, 2], [1, 16, 12, 10, 6, 11, 14], [0, 9, 12, 15, 1]]⟩)

theorem hitFive1427 : Blocked catalogue pc1427 :=
  Cover.sound (c := witnessFive1427) (by decide +kernel)

theorem readyFive1427 : Ready5 catalogue pc1427 :=
  Cover.ready5 (c := witnessFive1427) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1429 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 11, 12, 8, 10],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1429 : Blocked catalogue pc1429 :=
  Cover.sound (c := witnessFive1429) (by decide +kernel)

theorem readyFive1429 : Ready5 catalogue pc1429 :=
  Cover.ready5 (c := witnessFive1429) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1430 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 11, 12, 8, 10],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1430 : Blocked catalogue pc1430 :=
  Cover.sound (c := witnessFive1430) (by decide +kernel)

theorem readyFive1430 : Ready5 catalogue pc1430 :=
  Cover.ready5 (c := witnessFive1430) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1433 : Cover := (.leaf 47 ⟨[0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 11, 5, 10, 1, 2, 7, 9],[[6, 15, 12, 8, 7], [5, 13, 14, 15, 6], [8, 10, 15, 16, 9], [3, 14, 11, 5, 4], [1, 15, 11, 13, 3, 2], [1, 16, 12, 10, 6, 11, 14], [0, 9, 12, 15, 1]]⟩)

theorem hitFive1433 : Blocked catalogue pc1433 :=
  Cover.sound (c := witnessFive1433) (by decide +kernel)

theorem readyFive1433 : Ready5 catalogue pc1433 :=
  Cover.ready5 (c := witnessFive1433) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1434 : Cover := (.leaf 47 ⟨[0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 11, 5, 10, 1, 2, 7, 9],[[6, 15, 12, 8, 7], [5, 13, 14, 15, 6], [8, 10, 15, 16, 9], [3, 14, 11, 5, 4], [1, 15, 11, 13, 3, 2], [1, 16, 12, 10, 6, 11, 14], [0, 9, 12, 15, 1]]⟩)

theorem hitFive1434 : Blocked catalogue pc1434 :=
  Cover.sound (c := witnessFive1434) (by decide +kernel)

theorem readyFive1434 : Ready5 catalogue pc1434 :=
  Cover.ready5 (c := witnessFive1434) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1436 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 11, 12, 8, 10],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1436 : Blocked catalogue pc1436 :=
  Cover.sound (c := witnessFive1436) (by decide +kernel)

theorem readyFive1436 : Ready5 catalogue pc1436 :=
  Cover.ready5 (c := witnessFive1436) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

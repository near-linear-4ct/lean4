import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive1447 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1447 : Blocked catalogue pc1447 :=
  Cover.sound (c := witnessFive1447) (by decide +kernel)

theorem readyFive1447 : Ready5 catalogue pc1447 :=
  Cover.ready5 (c := witnessFive1447) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1451 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1451 : Blocked catalogue pc1451 :=
  Cover.sound (c := witnessFive1451) (by decide +kernel)

theorem readyFive1451 : Ready5 catalogue pc1451 :=
  Cover.ready5 (c := witnessFive1451) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1453 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1453 : Blocked catalogue pc1453 :=
  Cover.sound (c := witnessFive1453) (by decide +kernel)

theorem readyFive1453 : Ready5 catalogue pc1453 :=
  Cover.ready5 (c := witnessFive1453) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1454 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1454 : Blocked catalogue pc1454 :=
  Cover.sound (c := witnessFive1454) (by decide +kernel)

theorem readyFive1454 : Ready5 catalogue pc1454 :=
  Cover.ready5 (c := witnessFive1454) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1471 : Cover := (.leaf 47 ⟨[0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 4, 2, 9, 6, 1],[[7, 8, 12, 15, 6], [6, 15, 14, 13, 5], [9, 16, 15, 10, 8], [4, 5, 11, 14, 3], [2, 3, 13, 11, 15, 1], [14, 11, 6, 10, 12, 16, 1], [1, 15, 12, 9, 0]]⟩)

theorem hitFive1471 : Blocked catalogue pc1471 :=
  Cover.sound (c := witnessFive1471) (by decide +kernel)

theorem readyFive1471 : Ready5 catalogue pc1471 :=
  Cover.ready5 (c := witnessFive1471) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1480 : Cover := (.leaf 47 ⟨[0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 2, 7, 3, 4, 8, 5, 1],[[7, 8, 12, 15, 6], [6, 15, 14, 13, 5], [9, 16, 15, 10, 8], [4, 5, 11, 14, 3], [2, 3, 13, 11, 15, 1], [14, 11, 6, 10, 12, 16, 1], [1, 15, 12, 9, 0]]⟩)

theorem hitFive1480 : Blocked catalogue pc1480 :=
  Cover.sound (c := witnessFive1480) (by decide +kernel)

theorem readyFive1480 : Ready5 catalogue pc1480 :=
  Cover.ready5 (c := witnessFive1480) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1484 : Cover := (.leaf 47 ⟨[0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 4, 5, 9, 6, 1],[[7, 8, 12, 15, 6], [6, 15, 14, 13, 5], [9, 16, 15, 10, 8], [4, 5, 11, 14, 3], [2, 3, 13, 11, 15, 1], [14, 11, 6, 10, 12, 16, 1], [1, 15, 12, 9, 0]]⟩)

theorem hitFive1484 : Blocked catalogue pc1484 :=
  Cover.sound (c := witnessFive1484) (by decide +kernel)

theorem readyFive1484 : Ready5 catalogue pc1484 :=
  Cover.ready5 (c := witnessFive1484) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1486 : Cover := (.leaf 47 ⟨[0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 2, 7, 3, 4, 8, 5, 10],[[7, 8, 12, 15, 6], [6, 15, 14, 13, 5], [9, 16, 15, 10, 8], [4, 5, 11, 14, 3], [2, 3, 13, 11, 15, 1], [14, 11, 6, 10, 12, 16, 1], [1, 15, 12, 9, 0]]⟩)

theorem hitFive1486 : Blocked catalogue pc1486 :=
  Cover.sound (c := witnessFive1486) (by decide +kernel)

theorem readyFive1486 : Ready5 catalogue pc1486 :=
  Cover.ready5 (c := witnessFive1486) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

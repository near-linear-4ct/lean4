import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive627 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 1, 6, 3, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive627 : Blocked catalogue pc627 :=
  Cover.sound (c := witnessFive627) (by decide +kernel)

theorem readyFive627 : Ready5 catalogue pc627 :=
  Cover.ready5 (c := witnessFive627) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive631 : Cover := (.leaf 47 ⟨[0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 5, 7, 6, 9, 8, 3, 1],[[6, 15, 12, 8, 7], [5, 13, 14, 15, 6], [8, 10, 15, 16, 9], [3, 14, 11, 5, 4], [1, 15, 11, 13, 3, 2], [1, 16, 12, 10, 6, 11, 14], [0, 9, 12, 15, 1]]⟩)

theorem hitFive631 : Blocked catalogue pc631 :=
  Cover.sound (c := witnessFive631) (by decide +kernel)

theorem readyFive631 : Ready5 catalogue pc631 :=
  Cover.ready5 (c := witnessFive631) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive633 : Cover := (.leaf 50 ⟨[0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 2, 8, 1, 9, 5, 7, 3, 6],[[6, 14, 17, 8, 7], [1, 12, 16, 15, 13, 2], [0, 9, 16, 11, 1], [2, 11, 15, 4, 3], [5, 16, 17, 10, 6], [4, 13, 11, 16, 5], [5, 15, 11, 12, 9, 17, 14], [8, 10, 14, 16, 9]]⟩)

theorem hitFive633 : Blocked catalogue pc633 :=
  Cover.sound (c := witnessFive633) (by decide +kernel)

theorem readyFive633 : Ready5 catalogue pc633 :=
  Cover.ready5 (c := witnessFive633) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive634 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 6, 1, 7, 4, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive634 : Blocked catalogue pc634 :=
  Cover.sound (c := witnessFive634) (by decide +kernel)

theorem readyFive634 : Ready5 catalogue pc634 :=
  Cover.ready5 (c := witnessFive634) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive727 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 8, 1, 9, 4, 2],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hitFive727 : Blocked catalogue pc727 :=
  Cover.sound (c := witnessFive727) (by decide +kernel)

theorem readyFive727 : Ready5 catalogue pc727 :=
  Cover.ready5 (c := witnessFive727) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive737 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 9, 8, 3, 1],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hitFive737 : Blocked catalogue pc737 :=
  Cover.sound (c := witnessFive737) (by decide +kernel)

theorem readyFive737 : Ready5 catalogue pc737 :=
  Cover.ready5 (c := witnessFive737) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive753 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 9, 7, 8, 3, 6],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hitFive753 : Blocked catalogue pc753 :=
  Cover.sound (c := witnessFive753) (by decide +kernel)

theorem readyFive753 : Ready5 catalogue pc753 :=
  Cover.ready5 (c := witnessFive753) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive763 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 9, 7, 8, 3, 6],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hitFive763 : Blocked catalogue pc763 :=
  Cover.sound (c := witnessFive763) (by decide +kernel)

theorem readyFive763 : Ready5 catalogue pc763 :=
  Cover.ready5 (c := witnessFive763) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

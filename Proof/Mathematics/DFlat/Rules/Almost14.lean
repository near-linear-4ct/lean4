import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive779 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 10, 1, 2, 4, 3],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive779 : Blocked catalogue pc779 :=
  Cover.sound (c := witnessFive779) (by decide +kernel)

theorem readyFive779 : Ready5 catalogue pc779 :=
  Cover.ready5 (c := witnessFive779) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive787 : Cover := (.split 2 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 11, 3, 1, 5, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 43 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 11, 3, 2, 5, 4],[[2, 10, 13, 11, 1], [3, 4, 13, 9, 2], [9, 13, 12, 14, 1], [7, 8, 14, 11, 13, 6], [5, 6, 12, 11, 9, 10, 4], [1, 11, 12, 8, 0]]⟩))

theorem hitFive787 : Blocked catalogue pc787 :=
  Cover.sound (c := witnessFive787) (by decide +kernel)

theorem readyFive787 : Ready5 catalogue pc787 :=
  Cover.ready5 (c := witnessFive787) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive791 : Cover := (.leaf 50 ⟨[0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 3, 9, 10, 8, 1, 6, 4, 2],[[7, 8, 17, 14, 6], [2, 13, 15, 16, 12, 1], [1, 11, 16, 9, 0], [3, 4, 15, 11, 2], [6, 10, 17, 16, 5], [5, 16, 11, 13, 4], [14, 17, 9, 12, 11, 15, 5], [9, 16, 14, 10, 8]]⟩)

theorem hitFive791 : Blocked catalogue pc791 :=
  Cover.sound (c := witnessFive791) (by decide +kernel)

theorem readyFive791 : Ready5 catalogue pc791 :=
  Cover.ready5 (c := witnessFive791) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive793 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 11, 3, 1, 5, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive793 : Blocked catalogue pc793 :=
  Cover.sound (c := witnessFive793) (by decide +kernel)

theorem readyFive793 : Ready5 catalogue pc793 :=
  Cover.ready5 (c := witnessFive793) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive794 : Cover := (.split 3 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 11, 3, 1, 5, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 44 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 11, 5, 9, 10, 1],[[6, 11, 13, 12, 5], [2, 13, 11, 14, 1], [7, 8, 14, 10, 13, 9, 6], [4, 5, 9, 13, 3], [3, 12, 9, 11, 10, 2], [1, 10, 11, 8, 0]]⟩))

theorem hitFive794 : Blocked catalogue pc794 :=
  Cover.sound (c := witnessFive794) (by decide +kernel)

theorem readyFive794 : Ready5 catalogue pc794 :=
  Cover.ready5 (c := witnessFive794) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive805 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 10, 3, 1, 4, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive805 : Blocked catalogue pc805 :=
  Cover.sound (c := witnessFive805) (by decide +kernel)

theorem readyFive805 : Ready5 catalogue pc805 :=
  Cover.ready5 (c := witnessFive805) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive811 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 10, 3, 1, 4, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive811 : Blocked catalogue pc811 :=
  Cover.sound (c := witnessFive811) (by decide +kernel)

theorem readyFive811 : Ready5 catalogue pc811 :=
  Cover.ready5 (c := witnessFive811) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive812 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 10, 3, 1, 4, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive812 : Blocked catalogue pc812 :=
  Cover.sound (c := witnessFive812) (by decide +kernel)

theorem readyFive812 : Ready5 catalogue pc812 :=
  Cover.ready5 (c := witnessFive812) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

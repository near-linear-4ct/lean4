import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive561 : Cover := (.split 9 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 1, 3, 5, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 1, 3, 5, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩))

theorem hitFive561 : Blocked catalogue pc561 :=
  Cover.sound (c := witnessFive561) (by decide +kernel)

theorem readyFive561 : Ready5 catalogue pc561 :=
  Cover.ready5 (c := witnessFive561) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive562 : Cover := (.split 3 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 1, 3, 5, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 9, 2, 5, 8],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩))

theorem hitFive562 : Blocked catalogue pc562 :=
  Cover.sound (c := witnessFive562) (by decide +kernel)

theorem readyFive562 : Ready5 catalogue pc562 :=
  Cover.ready5 (c := witnessFive562) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive587 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 2, 3, 5],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive587 : Blocked catalogue pc587 :=
  Cover.sound (c := witnessFive587) (by decide +kernel)

theorem readyFive587 : Ready5 catalogue pc587 :=
  Cover.ready5 (c := witnessFive587) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive595 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 7, 2, 4, 6],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive595 : Blocked catalogue pc595 :=
  Cover.sound (c := witnessFive595) (by decide +kernel)

theorem readyFive595 : Ready5 catalogue pc595 :=
  Cover.ready5 (c := witnessFive595) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive599 : Cover := (.leaf 50 ⟨[0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 2, 8, 1, 9, 5, 7, 3, 6],[[7, 8, 17, 14, 6], [2, 13, 15, 16, 12, 1], [1, 11, 16, 9, 0], [3, 4, 15, 11, 2], [6, 10, 17, 16, 5], [5, 16, 11, 13, 4], [14, 17, 9, 12, 11, 15, 5], [9, 16, 14, 10, 8]]⟩)

theorem hitFive599 : Blocked catalogue pc599 :=
  Cover.sound (c := witnessFive599) (by decide +kernel)

theorem readyFive599 : Ready5 catalogue pc599 :=
  Cover.ready5 (c := witnessFive599) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive601 : Cover := (.leaf 47 ⟨[0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 5, 7, 6, 9, 8, 3, 1],[[7, 8, 12, 15, 6], [6, 15, 14, 13, 5], [9, 16, 15, 10, 8], [4, 5, 11, 14, 3], [2, 3, 13, 11, 15, 1], [14, 11, 6, 10, 12, 16, 1], [1, 15, 12, 9, 0]]⟩)

theorem hitFive601 : Blocked catalogue pc601 :=
  Cover.sound (c := witnessFive601) (by decide +kernel)

theorem readyFive601 : Ready5 catalogue pc601 :=
  Cover.ready5 (c := witnessFive601) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive602 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 7, 2, 4, 6],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive602 : Blocked catalogue pc602 :=
  Cover.sound (c := witnessFive602) (by decide +kernel)

theorem readyFive602 : Ready5 catalogue pc602 :=
  Cover.ready5 (c := witnessFive602) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive619 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 6, 1, 7, 4, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive619 : Blocked catalogue pc619 :=
  Cover.sound (c := witnessFive619) (by decide +kernel)

theorem readyFive619 : Ready5 catalogue pc619 :=
  Cover.ready5 (c := witnessFive619) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

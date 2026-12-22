import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive290 : Cover := (.split 2 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 19 ⟨[0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 8, 3, 4, 1, 2, 10, 5, 7],[[4, 17, 18, 16, 3], [8, 15, 14, 13, 7], [6, 7, 12, 14, 5], [5, 13, 12, 15, 17, 4], [9, 10, 17, 14, 12, 8], [2, 3, 11, 18, 1], [4, 14, 15, 10, 18, 11], [1, 16, 11, 17, 10, 0]]⟩))

theorem hitFive290 : Blocked catalogue pc290 :=
  Cover.sound (c := witnessFive290) (by decide +kernel)

theorem readyFive290 : Ready5 catalogue pc290 :=
  Cover.ready5 (c := witnessFive290) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive291 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hitFive291 : Blocked catalogue pc291 :=
  Cover.sound (c := witnessFive291) (by decide +kernel)

theorem readyFive291 : Ready5 catalogue pc291 :=
  Cover.ready5 (c := witnessFive291) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive308 : Cover := (.split 9 (.leaf 5 ⟨[0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 3, 2, 1, 9, 6, 7],[[11, 12, 7, 15, 14, 3], [5, 6, 12, 11, 4], [4, 10, 12, 9, 3], [7, 9, 11, 10, 6], [1, 14, 15, 8, 0], [2, 3, 9, 15, 13, 1], [8, 13, 14, 9, 7]]⟩) (.leaf 2822 ⟨[0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 8, 7, 4, 1, 9, 6, 2, 3],[[1, 14, 11, 3, 2], [10, 14, 15, 12, 3], [11, 15, 7, 16, 13, 3], [3, 12, 16, 17, 4], [0, 9, 15, 11, 10, 1], [7, 12, 11, 14, 9, 8], [6, 17, 13, 12, 7], [4, 13, 16, 6, 5]]⟩))

theorem hitFive308 : Blocked catalogue pc308 :=
  Cover.sound (c := witnessFive308) (by decide +kernel)

theorem readyFive308 : Ready5 catalogue pc308 :=
  Cover.ready5 (c := witnessFive308) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive320 : Cover := (.split 2 (.leaf 5 ⟨[0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 3, 2, 1, 9, 6, 7],[[11, 12, 7, 15, 14, 3], [5, 6, 12, 11, 4], [4, 10, 12, 9, 3], [7, 9, 11, 10, 6], [1, 14, 15, 8, 0], [2, 3, 9, 15, 13, 1], [8, 13, 14, 9, 7]]⟩) (.leaf 10 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 2, 3, 1, 9, 6, 7],[[11, 13, 8, 16, 15, 3], [4, 5, 12, 13, 10, 3], [6, 7, 13, 11, 5], [8, 10, 11, 12, 7], [1, 15, 16, 9, 0], [2, 3, 10, 16, 14, 1], [9, 14, 15, 10, 8]]⟩))

theorem hitFive320 : Blocked catalogue pc320 :=
  Cover.sound (c := witnessFive320) (by decide +kernel)

theorem readyFive320 : Ready5 catalogue pc320 :=
  Cover.ready5 (c := witnessFive320) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive322 : Cover := (.split 1 (.leaf 5 ⟨[0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 3, 2, 1, 9, 6, 7],[[11, 12, 7, 15, 14, 3], [5, 6, 12, 11, 4], [4, 10, 12, 9, 3], [7, 9, 11, 10, 6], [1, 14, 15, 8, 0], [2, 3, 9, 15, 13, 1], [8, 13, 14, 9, 7]]⟩) (.leaf 11 ⟨[0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 3, 1, 9, 4, 7, 2, 6],[[0, 9, 11, 15, 1], [7, 13, 15, 10, 9, 8], [4, 16, 14, 6, 5], [15, 11, 7, 14, 16, 2], [6, 12, 16, 13, 7], [1, 10, 11, 13, 2], [2, 13, 14, 12, 4, 3]]⟩))

theorem hitFive322 : Blocked catalogue pc322 :=
  Cover.sound (c := witnessFive322) (by decide +kernel)

theorem readyFive322 : Ready5 catalogue pc322 :=
  Cover.ready5 (c := witnessFive322) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive323 : Cover := (.leaf 5 ⟨[0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 3, 2, 1, 9, 6, 7],[[11, 12, 7, 15, 14, 3], [5, 6, 12, 11, 4], [4, 10, 12, 9, 3], [7, 9, 11, 10, 6], [1, 14, 15, 8, 0], [2, 3, 9, 15, 13, 1], [8, 13, 14, 9, 7]]⟩)

theorem hitFive323 : Blocked catalogue pc323 :=
  Cover.sound (c := witnessFive323) (by decide +kernel)

theorem readyFive323 : Ready5 catalogue pc323 :=
  Cover.ready5 (c := witnessFive323) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive332 : Cover := (.split 10 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive332 : Blocked catalogue pc332 :=
  Cover.sound (c := witnessFive332) (by decide +kernel)

theorem readyFive332 : Ready5 catalogue pc332 :=
  Cover.ready5 (c := witnessFive332) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive336 : Cover := (.split 3 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 20 ⟨[0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 8, 3, 5, 7, 1, 10, 4, 2],[[6, 16, 14, 13, 7], [0, 10, 17, 15, 18, 1], [2, 18, 15, 7, 11, 14], [2, 13, 11, 16, 4, 3], [7, 13, 18, 12, 17, 8], [4, 14, 11, 6, 5], [8, 15, 12, 10, 9], [1, 12, 15, 13, 2]]⟩))

theorem hitFive336 : Blocked catalogue pc336 :=
  Cover.sound (c := witnessFive336) (by decide +kernel)

theorem readyFive336 : Ready5 catalogue pc336 :=
  Cover.ready5 (c := witnessFive336) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

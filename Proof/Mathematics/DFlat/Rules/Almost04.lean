import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive195 : Cover := (.split 1 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 9, 6, 7, 8],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 9, 6, 7, 8],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive195 : Blocked catalogue pc195 :=
  Cover.sound (c := witnessFive195) (by decide +kernel)

theorem readyFive195 : Ready5 catalogue pc195 :=
  Cover.ready5 (c := witnessFive195) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive212 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 6, 5, 8, 7],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hitFive212 : Blocked catalogue pc212 :=
  Cover.sound (c := witnessFive212) (by decide +kernel)

theorem readyFive212 : Ready5 catalogue pc212 :=
  Cover.ready5 (c := witnessFive212) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive220 : Cover := (.split 8 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 7, 6, 9, 8],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 12 ⟨[0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 4, 3, 2, 6, 1, 8, 9, 7],[[4, 14, 12, 8, 17, 13], [6, 7, 12, 14, 5], [8, 10, 14, 11, 7], [4, 10, 17, 15, 16, 3], [5, 11, 12, 10, 4], [1, 16, 13, 17, 9, 0], [2, 3, 13, 15, 1], [9, 15, 13, 10, 8]]⟩))

theorem hitFive220 : Blocked catalogue pc220 :=
  Cover.sound (c := witnessFive220) (by decide +kernel)

theorem readyFive220 : Ready5 catalogue pc220 :=
  Cover.ready5 (c := witnessFive220) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive224 : Cover := (.split 2 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 7, 6, 9, 8],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 7, 6, 9, 8],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive224 : Blocked catalogue pc224 :=
  Cover.sound (c := witnessFive224) (by decide +kernel)

theorem readyFive224 : Ready5 catalogue pc224 :=
  Cover.ready5 (c := witnessFive224) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive226 : Cover := (.split 7 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 7, 6, 9, 8],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 13 ⟨[0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 2, 7, 1, 4, 6, 9, 8, 3],[[1, 13, 12, 17, 2], [0, 9, 16, 14, 13, 1], [4, 17, 10, 13, 5], [1, 11, 14, 5, 12, 10], [5, 13, 11, 16, 15, 6], [6, 14, 16, 8, 7], [8, 15, 14, 11, 9], [2, 10, 12, 4, 3]]⟩))

theorem hitFive226 : Blocked catalogue pc226 :=
  Cover.sound (c := witnessFive226) (by decide +kernel)

theorem readyFive226 : Ready5 catalogue pc226 :=
  Cover.ready5 (c := witnessFive226) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive227 : Cover := (.split 1 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 7, 6, 9, 8],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 7, 6, 9, 8],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive227 : Blocked catalogue pc227 :=
  Cover.sound (c := witnessFive227) (by decide +kernel)

theorem readyFive227 : Ready5 catalogue pc227 :=
  Cover.ready5 (c := witnessFive227) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive236 : Cover := (.split 3 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 8, 7, 10, 9],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive236 : Blocked catalogue pc236 :=
  Cover.sound (c := witnessFive236) (by decide +kernel)

theorem readyFive236 : Ready5 catalogue pc236 :=
  Cover.ready5 (c := witnessFive236) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive240 : Cover := (.split 9 (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hitFive240 : Blocked catalogue pc240 :=
  Cover.sound (c := witnessFive240) (by decide +kernel)

theorem readyFive240 : Ready5 catalogue pc240 :=
  Cover.ready5 (c := witnessFive240) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

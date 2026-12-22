import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive935 : Cover := (.leaf 73 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 2, 5, 7, 11, 6, 10],[[6, 11, 12, 8, 7], [5, 13, 12, 10, 6], [10, 11, 13, 14, 8], [4, 16, 14, 12, 11, 5], [8, 12, 13, 16, 15, 17, 9], [1, 17, 14, 16, 3, 2], [3, 15, 14, 13, 4], [0, 9, 14, 15, 1]]⟩)

theorem hitFive935 : Blocked catalogue pc935 :=
  Cover.sound (c := witnessFive935) (by decide +kernel)

theorem readyFive935 : Ready5 catalogue pc935 :=
  Cover.ready5 (c := witnessFive935) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive951 : Cover := (.leaf 73 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 2, 11, 5, 9, 10, 8],[[7, 8, 12, 11, 6], [6, 10, 12, 13, 5], [8, 14, 13, 11, 10], [5, 11, 12, 14, 16, 4], [9, 17, 15, 16, 13, 12, 8], [2, 3, 16, 14, 17, 1], [4, 13, 14, 15, 3], [1, 15, 14, 9, 0]]⟩)

theorem hitFive951 : Blocked catalogue pc951 :=
  Cover.sound (c := witnessFive951) (by decide +kernel)

theorem readyFive951 : Ready5 catalogue pc951 :=
  Cover.ready5 (c := witnessFive951) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive975 : Cover := (.split 2 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 4, 5, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 10, 4, 1, 5, 3],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩))

theorem hitFive975 : Blocked catalogue pc975 :=
  Cover.sound (c := witnessFive975) (by decide +kernel)

theorem readyFive975 : Ready5 catalogue pc975 :=
  Cover.ready5 (c := witnessFive975) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive983 : Cover := (.leaf 332 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 7, 8, 3, 6, 2, 5, 9],[[8, 13, 18, 17, 7], [9, 14, 16, 18, 12, 8], [10, 11, 19, 16, 13, 9], [3, 4, 18, 16, 2], [2, 15, 18, 13, 14, 19, 1], [6, 7, 12, 18, 5], [5, 17, 12, 13, 16, 15, 4], [1, 16, 14, 11, 0]]⟩)

theorem hitFive983 : Blocked catalogue pc983 :=
  Cover.sound (c := witnessFive983) (by decide +kernel)

theorem readyFive983 : Ready5 catalogue pc983 :=
  Cover.ready5 (c := witnessFive983) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive987 : Cover := (.leaf 47 ⟨[0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 2, 10, 1, 4, 7, 5, 3],[[6, 15, 12, 8, 7], [5, 13, 14, 15, 6], [8, 10, 15, 16, 9], [3, 14, 11, 5, 4], [1, 15, 11, 13, 3, 2], [1, 16, 12, 10, 6, 11, 14], [0, 9, 12, 15, 1]]⟩)

theorem hitFive987 : Blocked catalogue pc987 :=
  Cover.sound (c := witnessFive987) (by decide +kernel)

theorem readyFive987 : Ready5 catalogue pc987 :=
  Cover.ready5 (c := witnessFive987) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive989 : Cover := (.split 2 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 11, 3, 1, 6, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 43 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 11, 8, 6, 5],[[1, 11, 13, 10, 2], [2, 9, 13, 4, 3], [1, 14, 12, 13, 9], [6, 13, 11, 14, 8, 7], [4, 10, 9, 11, 12, 6, 5], [0, 8, 12, 11, 1]]⟩))

theorem hitFive989 : Blocked catalogue pc989 :=
  Cover.sound (c := witnessFive989) (by decide +kernel)

theorem readyFive989 : Ready5 catalogue pc989 :=
  Cover.ready5 (c := witnessFive989) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive990 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 11, 3, 1, 6, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive990 : Blocked catalogue pc990 :=
  Cover.sound (c := witnessFive990) (by decide +kernel)

theorem readyFive990 : Ready5 catalogue pc990 :=
  Cover.ready5 (c := witnessFive990) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive999 : Cover := (.leaf 632 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 7, 9, 10, 2, 1, 6, 4, 3, 11],[[8, 15, 14, 19, 22, 9], [3, 18, 19, 13, 15, 16, 4], [6, 16, 14, 13, 8, 7], [4, 14, 15, 6, 5], [0, 12, 21, 19, 18, 1], [1, 17, 19, 14, 3, 2], [14, 18, 17, 21, 20, 22, 13], [10, 22, 19, 21, 11], [11, 20, 19, 17, 12], [9, 13, 19, 20, 10]]⟩)

theorem hitFive999 : Blocked catalogue pc999 :=
  Cover.sound (c := witnessFive999) (by decide +kernel)

theorem readyFive999 : Ready5 catalogue pc999 :=
  Cover.ready5 (c := witnessFive999) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

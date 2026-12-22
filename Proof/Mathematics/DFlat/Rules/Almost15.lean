import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive817 : Cover := (.leaf 50 ⟨[0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 1, 9, 10, 8, 2, 6, 4, 3],[[7, 8, 17, 14, 6], [2, 13, 15, 16, 12, 1], [1, 11, 16, 9, 0], [3, 4, 15, 11, 2], [6, 10, 17, 16, 5], [5, 16, 11, 13, 4], [14, 17, 9, 12, 11, 15, 5], [9, 16, 14, 10, 8]]⟩)

theorem hitFive817 : Blocked catalogue pc817 :=
  Cover.sound (c := witnessFive817) (by decide +kernel)

theorem readyFive817 : Ready5 catalogue pc817 :=
  Cover.ready5 (c := witnessFive817) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive819 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 11, 4, 1, 5, 3],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive819 : Blocked catalogue pc819 :=
  Cover.sound (c := witnessFive819) (by decide +kernel)

theorem readyFive819 : Ready5 catalogue pc819 :=
  Cover.ready5 (c := witnessFive819) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive820 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 11, 4, 1, 5, 3],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive820 : Blocked catalogue pc820 :=
  Cover.sound (c := witnessFive820) (by decide +kernel)

theorem readyFive820 : Ready5 catalogue pc820 :=
  Cover.ready5 (c := witnessFive820) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive823 : Cover := (.leaf 50 ⟨[0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 1, 9, 10, 8, 2, 6, 4, 3],[[7, 8, 17, 14, 6], [2, 13, 15, 16, 12, 1], [1, 11, 16, 9, 0], [3, 4, 15, 11, 2], [6, 10, 17, 16, 5], [5, 16, 11, 13, 4], [14, 17, 9, 12, 11, 15, 5], [9, 16, 14, 10, 8]]⟩)

theorem hitFive823 : Blocked catalogue pc823 :=
  Cover.sound (c := witnessFive823) (by decide +kernel)

theorem readyFive823 : Ready5 catalogue pc823 :=
  Cover.ready5 (c := witnessFive823) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive824 : Cover := (.leaf 50 ⟨[0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 1, 9, 10, 8, 2, 6, 4, 3],[[7, 8, 17, 14, 6], [2, 13, 15, 16, 12, 1], [1, 11, 16, 9, 0], [3, 4, 15, 11, 2], [6, 10, 17, 16, 5], [5, 16, 11, 13, 4], [14, 17, 9, 12, 11, 15, 5], [9, 16, 14, 10, 8]]⟩)

theorem hitFive824 : Blocked catalogue pc824 :=
  Cover.sound (c := witnessFive824) (by decide +kernel)

theorem readyFive824 : Ready5 catalogue pc824 :=
  Cover.ready5 (c := witnessFive824) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive826 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 11, 4, 1, 5, 3],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive826 : Blocked catalogue pc826 :=
  Cover.sound (c := witnessFive826) (by decide +kernel)

theorem readyFive826 : Ready5 catalogue pc826 :=
  Cover.ready5 (c := witnessFive826) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive849 : Cover := (.split 2 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 3, 5, 11],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 43 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 11, 3, 2, 5, 4],[[1, 11, 13, 10, 2], [2, 9, 13, 4, 3], [1, 14, 12, 13, 9], [6, 13, 11, 14, 8, 7], [4, 10, 9, 11, 12, 6, 5], [0, 8, 12, 11, 1]]⟩))

theorem hitFive849 : Blocked catalogue pc849 :=
  Cover.sound (c := witnessFive849) (by decide +kernel)

theorem readyFive849 : Ready5 catalogue pc849 :=
  Cover.ready5 (c := witnessFive849) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive857 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 1, 4, 10],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive857 : Blocked catalogue pc857 :=
  Cover.sound (c := witnessFive857) (by decide +kernel)

theorem readyFive857 : Ready5 catalogue pc857 :=
  Cover.ready5 (c := witnessFive857) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

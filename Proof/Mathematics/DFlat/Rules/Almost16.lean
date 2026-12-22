import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive861 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 5, 11],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive861 : Blocked catalogue pc861 :=
  Cover.sound (c := witnessFive861) (by decide +kernel)

theorem readyFive861 : Ready5 catalogue pc861 :=
  Cover.ready5 (c := witnessFive861) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive863 : Cover := (.leaf 50 ⟨[0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 2, 9, 10, 8, 3, 6, 4, 1],[[6, 14, 17, 8, 7], [1, 12, 16, 15, 13, 2], [0, 9, 16, 11, 1], [2, 11, 15, 4, 3], [5, 16, 17, 10, 6], [4, 13, 11, 16, 5], [5, 15, 11, 12, 9, 17, 14], [8, 10, 14, 16, 9]]⟩)

theorem hitFive863 : Blocked catalogue pc863 :=
  Cover.sound (c := witnessFive863) (by decide +kernel)

theorem readyFive863 : Ready5 catalogue pc863 :=
  Cover.ready5 (c := witnessFive863) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive864 : Cover := (.split 2 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 5, 11],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 44 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 5, 3, 2, 11],[[6, 11, 13, 12, 5], [2, 13, 11, 14, 1], [7, 8, 14, 10, 13, 9, 6], [4, 5, 9, 13, 3], [3, 12, 9, 11, 10, 2], [1, 10, 11, 8, 0]]⟩))

theorem hitFive864 : Blocked catalogue pc864 :=
  Cover.sound (c := witnessFive864) (by decide +kernel)

theorem readyFive864 : Ready5 catalogue pc864 :=
  Cover.ready5 (c := witnessFive864) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive875 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 3, 4, 10],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive875 : Blocked catalogue pc875 :=
  Cover.sound (c := witnessFive875) (by decide +kernel)

theorem readyFive875 : Ready5 catalogue pc875 :=
  Cover.ready5 (c := witnessFive875) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive879 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 4, 5, 11],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive879 : Blocked catalogue pc879 :=
  Cover.sound (c := witnessFive879) (by decide +kernel)

theorem readyFive879 : Ready5 catalogue pc879 :=
  Cover.ready5 (c := witnessFive879) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive881 : Cover := (.leaf 50 ⟨[0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 1, 9, 10, 8, 2, 6, 4, 3],[[6, 14, 17, 8, 7], [1, 12, 16, 15, 13, 2], [0, 9, 16, 11, 1], [2, 11, 15, 4, 3], [5, 16, 17, 10, 6], [4, 13, 11, 16, 5], [5, 15, 11, 12, 9, 17, 14], [8, 10, 14, 16, 9]]⟩)

theorem hitFive881 : Blocked catalogue pc881 :=
  Cover.sound (c := witnessFive881) (by decide +kernel)

theorem readyFive881 : Ready5 catalogue pc881 :=
  Cover.ready5 (c := witnessFive881) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive882 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 4, 5, 11],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive882 : Blocked catalogue pc882 :=
  Cover.sound (c := witnessFive882) (by decide +kernel)

theorem readyFive882 : Ready5 catalogue pc882 :=
  Cover.ready5 (c := witnessFive882) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive887 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 3, 4, 10],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive887 : Blocked catalogue pc887 :=
  Cover.sound (c := witnessFive887) (by decide +kernel)

theorem readyFive887 : Ready5 catalogue pc887 :=
  Cover.ready5 (c := witnessFive887) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

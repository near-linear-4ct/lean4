import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive890 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 3, 4, 10],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive890 : Blocked catalogue pc890 :=
  Cover.sound (c := witnessFive890) (by decide +kernel)

theorem readyFive890 : Ready5 catalogue pc890 :=
  Cover.ready5 (c := witnessFive890) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive893 : Cover := (.leaf 50 ⟨[0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 1, 9, 10, 8, 2, 6, 4, 3],[[6, 14, 17, 8, 7], [1, 12, 16, 15, 13, 2], [0, 9, 16, 11, 1], [2, 11, 15, 4, 3], [5, 16, 17, 10, 6], [4, 13, 11, 16, 5], [5, 15, 11, 12, 9, 17, 14], [8, 10, 14, 16, 9]]⟩)

theorem hitFive893 : Blocked catalogue pc893 :=
  Cover.sound (c := witnessFive893) (by decide +kernel)

theorem readyFive893 : Ready5 catalogue pc893 :=
  Cover.ready5 (c := witnessFive893) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive894 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 4, 5, 11],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive894 : Blocked catalogue pc894 :=
  Cover.sound (c := witnessFive894) (by decide +kernel)

theorem readyFive894 : Ready5 catalogue pc894 :=
  Cover.ready5 (c := witnessFive894) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive896 : Cover := (.leaf 50 ⟨[0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 1, 9, 10, 8, 2, 6, 4, 3],[[6, 14, 17, 8, 7], [1, 12, 16, 15, 13, 2], [0, 9, 16, 11, 1], [2, 11, 15, 4, 3], [5, 16, 17, 10, 6], [4, 13, 11, 16, 5], [5, 15, 11, 12, 9, 17, 14], [8, 10, 14, 16, 9]]⟩)

theorem hitFive896 : Blocked catalogue pc896 :=
  Cover.sound (c := witnessFive896) (by decide +kernel)

theorem readyFive896 : Ready5 catalogue pc896 :=
  Cover.ready5 (c := witnessFive896) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive911 : Cover := (.leaf 44 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 6, 3, 4, 12],[[6, 11, 13, 12, 5], [2, 13, 11, 14, 1], [7, 8, 14, 10, 13, 9, 6], [4, 5, 9, 13, 3], [3, 12, 9, 11, 10, 2], [1, 10, 11, 8, 0]]⟩)

theorem hitFive911 : Blocked catalogue pc911 :=
  Cover.sound (c := witnessFive911) (by decide +kernel)

theorem readyFive911 : Ready5 catalogue pc911 :=
  Cover.ready5 (c := witnessFive911) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive915 : Cover := (.leaf 44 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 6, 3, 4, 12],[[6, 11, 13, 12, 5], [2, 13, 11, 14, 1], [7, 8, 14, 10, 13, 9, 6], [4, 5, 9, 13, 3], [3, 12, 9, 11, 10, 2], [1, 10, 11, 8, 0]]⟩)

theorem hitFive915 : Blocked catalogue pc915 :=
  Cover.sound (c := witnessFive915) (by decide +kernel)

theorem readyFive915 : Ready5 catalogue pc915 :=
  Cover.ready5 (c := witnessFive915) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive917 : Cover := (.leaf 44 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 6, 3, 4, 12],[[6, 11, 13, 12, 5], [2, 13, 11, 14, 1], [7, 8, 14, 10, 13, 9, 6], [4, 5, 9, 13, 3], [3, 12, 9, 11, 10, 2], [1, 10, 11, 8, 0]]⟩)

theorem hitFive917 : Blocked catalogue pc917 :=
  Cover.sound (c := witnessFive917) (by decide +kernel)

theorem readyFive917 : Ready5 catalogue pc917 :=
  Cover.ready5 (c := witnessFive917) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive918 : Cover := (.leaf 44 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 6, 3, 4, 12],[[6, 11, 13, 12, 5], [2, 13, 11, 14, 1], [7, 8, 14, 10, 13, 9, 6], [4, 5, 9, 13, 3], [3, 12, 9, 11, 10, 2], [1, 10, 11, 8, 0]]⟩)

theorem hitFive918 : Blocked catalogue pc918 :=
  Cover.sound (c := witnessFive918) (by decide +kernel)

theorem readyFive918 : Ready5 catalogue pc918 :=
  Cover.ready5 (c := witnessFive918) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

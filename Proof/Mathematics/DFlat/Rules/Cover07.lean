import DFlat.Structure.Catalogue
import DFlat.Rules.Cases

namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def proof919 : Cover := (.leaf 44 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 6, 3, 4, 12],[[6, 11, 13, 12, 5], [2, 13, 11, 14, 1], [7, 8, 14, 10, 13, 9, 6], [4, 5, 9, 13, 3], [3, 12, 9, 11, 10, 2], [1, 10, 11, 8, 0]]⟩)

theorem hit919 : Blocked catalogue pc919 :=
  Cover.sound (c := proof919) (by decide +kernel)


noncomputable def proof991 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 11, 3, 1, 6, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit991 : Blocked catalogue pc991 :=
  Cover.sound (c := proof991) (by decide +kernel)


noncomputable def proof1031 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 5, 3, 4, 7, 2],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hit1031 : Blocked catalogue pc1031 :=
  Cover.sound (c := proof1031) (by decide +kernel)


noncomputable def proof1039 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 5, 3, 4, 7, 2],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hit1039 : Blocked catalogue pc1039 :=
  Cover.sound (c := proof1039) (by decide +kernel)


noncomputable def proof1083 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 1, 6, 3],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1083 : Blocked catalogue pc1083 :=
  Cover.sound (c := proof1083) (by decide +kernel)


noncomputable def proof1123 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 1, 5, 7, 12],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hit1123 : Blocked catalogue pc1123 :=
  Cover.sound (c := proof1123) (by decide +kernel)


noncomputable def proof1131 : Cover := (.leaf 46 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 5, 4, 7, 12],[[6, 7, 13, 10, 5], [5, 9, 13, 12, 4], [2, 12, 13, 14, 1], [3, 4, 10, 13, 11, 2], [8, 14, 11, 12, 10, 9, 7], [1, 11, 13, 8, 0]]⟩)

theorem hit1131 : Blocked catalogue pc1131 :=
  Cover.sound (c := proof1131) (by decide +kernel)


noncomputable def proof1207 : Cover := (.split 2 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 8, 5, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 8, 5, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩))

theorem hit1207 : Blocked catalogue pc1207 :=
  Cover.sound (c := proof1207) (by decide +kernel)

end DFlat.Rules

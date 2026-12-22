import DFlat.Structure.Catalogue
import DFlat.Rules.Cases

namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def proof1395 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 10, 6, 8],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1395 : Blocked catalogue pc1395 :=
  Cover.sound (c := proof1395) (by decide +kernel)


noncomputable def proof1399 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 10, 6, 8],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1399 : Blocked catalogue pc1399 :=
  Cover.sound (c := proof1399) (by decide +kernel)


noncomputable def proof1401 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 10, 6, 8],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1401 : Blocked catalogue pc1401 :=
  Cover.sound (c := proof1401) (by decide +kernel)


noncomputable def proof1402 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 10, 6, 8],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1402 : Blocked catalogue pc1402 :=
  Cover.sound (c := proof1402) (by decide +kernel)


noncomputable def proof1403 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 10, 6, 8],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1403 : Blocked catalogue pc1403 :=
  Cover.sound (c := proof1403) (by decide +kernel)


noncomputable def proof1423 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 11, 7, 9],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1423 : Blocked catalogue pc1423 :=
  Cover.sound (c := proof1423) (by decide +kernel)


noncomputable def proof1431 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 11, 12, 8, 10],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1431 : Blocked catalogue pc1431 :=
  Cover.sound (c := proof1431) (by decide +kernel)


noncomputable def proof1435 : Cover := (.leaf 47 ⟨[0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 11, 5, 10, 1, 2, 7, 9],[[6, 15, 12, 8, 7], [5, 13, 14, 15, 6], [8, 10, 15, 16, 9], [3, 14, 11, 5, 4], [1, 15, 11, 13, 3, 2], [1, 16, 12, 10, 6, 11, 14], [0, 9, 12, 15, 1]]⟩)

theorem hit1435 : Blocked catalogue pc1435 :=
  Cover.sound (c := proof1435) (by decide +kernel)

end DFlat.Rules

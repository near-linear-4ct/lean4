import DFlat.Structure.Catalogue
import DFlat.Rules.Cases

namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def proof1299 : Cover := (.leaf 47 ⟨[0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 11, 5, 10, 1, 2, 7, 9],[[7, 8, 12, 15, 6], [6, 15, 14, 13, 5], [9, 16, 15, 10, 8], [4, 5, 11, 14, 3], [2, 3, 13, 11, 15, 1], [14, 11, 6, 10, 12, 16, 1], [1, 15, 12, 9, 0]]⟩)

theorem hit1299 : Blocked catalogue pc1299 :=
  Cover.sound (c := proof1299) (by decide +kernel)


noncomputable def proof1303 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 10, 12, 11, 8, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1303 : Blocked catalogue pc1303 :=
  Cover.sound (c := proof1303) (by decide +kernel)


noncomputable def proof1305 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 10, 12, 11, 8, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1305 : Blocked catalogue pc1305 :=
  Cover.sound (c := proof1305) (by decide +kernel)


noncomputable def proof1306 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 10, 12, 11, 8, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1306 : Blocked catalogue pc1306 :=
  Cover.sound (c := proof1306) (by decide +kernel)


noncomputable def proof1307 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 10, 12, 11, 8, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1307 : Blocked catalogue pc1307 :=
  Cover.sound (c := proof1307) (by decide +kernel)


noncomputable def proof1339 : Cover := (.split 2 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩))

theorem hit1339 : Blocked catalogue pc1339 :=
  Cover.sound (c := proof1339) (by decide +kernel)


noncomputable def proof1359 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1359 : Blocked catalogue pc1359 :=
  Cover.sound (c := proof1359) (by decide +kernel)


noncomputable def proof1387 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 10, 6, 8],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1387 : Blocked catalogue pc1387 :=
  Cover.sound (c := proof1387) (by decide +kernel)

end DFlat.Rules

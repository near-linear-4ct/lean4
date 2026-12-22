import DFlat.Structure.Catalogue
import DFlat.Rules.Cases

namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def proof1227 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 8, 5, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1227 : Blocked catalogue pc1227 :=
  Cover.sound (c := proof1227) (by decide +kernel)


noncomputable def proof1255 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 8, 10, 9, 6, 5],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1255 : Blocked catalogue pc1255 :=
  Cover.sound (c := proof1255) (by decide +kernel)


noncomputable def proof1263 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 8, 10, 9, 6, 5],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1263 : Blocked catalogue pc1263 :=
  Cover.sound (c := proof1263) (by decide +kernel)


noncomputable def proof1267 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 8, 10, 9, 6, 5],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1267 : Blocked catalogue pc1267 :=
  Cover.sound (c := proof1267) (by decide +kernel)


noncomputable def proof1269 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 8, 10, 9, 6, 5],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1269 : Blocked catalogue pc1269 :=
  Cover.sound (c := proof1269) (by decide +kernel)


noncomputable def proof1270 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 8, 10, 9, 6, 5],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1270 : Blocked catalogue pc1270 :=
  Cover.sound (c := proof1270) (by decide +kernel)


noncomputable def proof1271 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 8, 10, 9, 6, 5],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1271 : Blocked catalogue pc1271 :=
  Cover.sound (c := proof1271) (by decide +kernel)


noncomputable def proof1291 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 9, 11, 10, 7, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1291 : Blocked catalogue pc1291 :=
  Cover.sound (c := proof1291) (by decide +kernel)

end DFlat.Rules

import DFlat.Structure.Catalogue
import DFlat.Rules.Cases

namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def proof396 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 8, 6, 10, 9],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hit396 : Blocked catalogue pc396 :=
  Cover.sound (c := proof396) (by decide +kernel)


noncomputable def proof404 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hit404 : Blocked catalogue pc404 :=
  Cover.sound (c := proof404) (by decide +kernel)


noncomputable def proof420 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 9, 7, 11, 10],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hit420 : Blocked catalogue pc420 :=
  Cover.sound (c := proof420) (by decide +kernel)


noncomputable def proof452 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 10, 6, 8, 9],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hit452 : Blocked catalogue pc452 :=
  Cover.sound (c := proof452) (by decide +kernel)


noncomputable def proof468 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hit468 : Blocked catalogue pc468 :=
  Cover.sound (c := proof468) (by decide +kernel)


noncomputable def proof484 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 11, 7, 9, 10],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hit484 : Blocked catalogue pc484 :=
  Cover.sound (c := proof484) (by decide +kernel)


noncomputable def proof500 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 3, 1, 5, 4],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hit500 : Blocked catalogue pc500 :=
  Cover.sound (c := proof500) (by decide +kernel)


noncomputable def proof563 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 1, 3, 5, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit563 : Blocked catalogue pc563 :=
  Cover.sound (c := proof563) (by decide +kernel)

end DFlat.Rules

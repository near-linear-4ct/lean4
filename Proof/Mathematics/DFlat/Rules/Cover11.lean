import DFlat.Structure.Catalogue
import DFlat.Rules.Cases

namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def proof1437 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 11, 12, 8, 10],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1437 : Blocked catalogue pc1437 :=
  Cover.sound (c := proof1437) (by decide +kernel)


noncomputable def proof1438 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 11, 12, 8, 10],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1438 : Blocked catalogue pc1438 :=
  Cover.sound (c := proof1438) (by decide +kernel)


noncomputable def proof1439 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 11, 12, 8, 10],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1439 : Blocked catalogue pc1439 :=
  Cover.sound (c := proof1439) (by decide +kernel)


noncomputable def proof1455 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit1455 : Blocked catalogue pc1455 :=
  Cover.sound (c := proof1455) (by decide +kernel)


noncomputable def proof1488 : Cover := (.leaf 47 ⟨[0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 4, 5, 9, 6, 1],[[7, 8, 12, 15, 6], [6, 15, 14, 13, 5], [9, 16, 15, 10, 8], [4, 5, 11, 14, 3], [2, 3, 13, 11, 15, 1], [14, 11, 6, 10, 12, 16, 1], [1, 15, 12, 9, 0]]⟩)

theorem hit1488 : Blocked catalogue pc1488 :=
  Cover.sound (c := proof1488) (by decide +kernel)


noncomputable def proof1520 : Cover := (.leaf 47 ⟨[0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 2, 8, 3, 1, 9, 6, 4],[[7, 8, 12, 15, 6], [6, 15, 14, 13, 5], [9, 16, 15, 10, 8], [4, 5, 11, 14, 3], [2, 3, 13, 11, 15, 1], [14, 11, 6, 10, 12, 16, 1], [1, 15, 12, 9, 0]]⟩)

theorem hit1520 : Blocked catalogue pc1520 :=
  Cover.sound (c := proof1520) (by decide +kernel)


noncomputable def proof1553 : Cover := (.leaf 47 ⟨[0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 2, 7, 3, 4, 8, 5, 10],[[6, 15, 12, 8, 7], [5, 13, 14, 15, 6], [8, 10, 15, 16, 9], [3, 14, 11, 5, 4], [1, 15, 11, 13, 3, 2], [1, 16, 12, 10, 6, 11, 14], [0, 9, 12, 15, 1]]⟩)

theorem hit1553 : Blocked catalogue pc1553 :=
  Cover.sound (c := proof1553) (by decide +kernel)


noncomputable def proof1585 : Cover := (.leaf 47 ⟨[0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 2, 7, 3, 1, 8, 5, 10],[[6, 15, 12, 8, 7], [5, 13, 14, 15, 6], [8, 10, 15, 16, 9], [3, 14, 11, 5, 4], [1, 15, 11, 13, 3, 2], [1, 16, 12, 10, 6, 11, 14], [0, 9, 12, 15, 1]]⟩)

theorem hit1585 : Blocked catalogue pc1585 :=
  Cover.sound (c := proof1585) (by decide +kernel)

end DFlat.Rules

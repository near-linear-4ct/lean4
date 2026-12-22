import DFlat.Structure.Catalogue
import DFlat.Rules.Cases

namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def proof36 : Cover := (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 2, 6, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)

theorem hit36 : Blocked catalogue pc36 :=
  Cover.sound (c := proof36) (by decide +kernel)


noncomputable def proof52 : Cover := (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 4, 6, 5],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)

theorem hit52 : Blocked catalogue pc52 :=
  Cover.sound (c := proof52) (by decide +kernel)


noncomputable def proof64 : Cover := (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 3, 6, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 7, 6, 3, 5],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hit64 : Blocked catalogue pc64 :=
  Cover.sound (c := proof64) (by decide +kernel)


noncomputable def proof70 : Cover := (.split 5 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 3, 6, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 3, 6, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩))

theorem hit70 : Blocked catalogue pc70 :=
  Cover.sound (c := proof70) (by decide +kernel)


noncomputable def proof73 : Cover := (.split 1 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 3, 6, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 3, 5, 6],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩))

theorem hit73 : Blocked catalogue pc73 :=
  Cover.sound (c := proof73) (by decide +kernel)


noncomputable def proof76 : Cover := (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 3, 6, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)

theorem hit76 : Blocked catalogue pc76 :=
  Cover.sound (c := proof76) (by decide +kernel)


noncomputable def proof96 : Cover := (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 2, 6, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 3, 6, 7, 5],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem hit96 : Blocked catalogue pc96 :=
  Cover.sound (c := proof96) (by decide +kernel)


noncomputable def proof104 : Cover := (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 5, 6, 4],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)

theorem hit104 : Blocked catalogue pc104 :=
  Cover.sound (c := proof104) (by decide +kernel)

end DFlat.Rules

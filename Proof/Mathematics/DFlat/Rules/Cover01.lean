import DFlat.Structure.Catalogue
import DFlat.Rules.Cases

namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def proof110 : Cover := (.split 1 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 2, 6, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 6, 5, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩))

theorem hit110 : Blocked catalogue pc110 :=
  Cover.sound (c := proof110) (by decide +kernel)


noncomputable def proof113 : Cover := (.split 5 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 2, 6, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 2, 6, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩))

theorem hit113 : Blocked catalogue pc113 :=
  Cover.sound (c := proof113) (by decide +kernel)


noncomputable def proof116 : Cover := (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 2, 6, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)

theorem hit116 : Blocked catalogue pc116 :=
  Cover.sound (c := proof116) (by decide +kernel)


noncomputable def proof128 : Cover := (.split 2 (.split 7 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)) (.split 7 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 7, 8, 6],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 3, 2, 4, 1],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)))

theorem hit128 : Blocked catalogue pc128 :=
  Cover.sound (c := proof128) (by decide +kernel)


noncomputable def proof134 : Cover := (.split 1 (.split 7 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)) (.split 7 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 7, 6, 4],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)))

theorem hit134 : Blocked catalogue pc134 :=
  Cover.sound (c := proof134) (by decide +kernel)


noncomputable def proof137 : Cover := (.split 6 (.split 7 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)) (.split 7 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)))

theorem hit137 : Blocked catalogue pc137 :=
  Cover.sound (c := proof137) (by decide +kernel)


noncomputable def proof140 : Cover := (.split 7 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩))

theorem hit140 : Blocked catalogue pc140 :=
  Cover.sound (c := proof140) (by decide +kernel)


noncomputable def proof146 : Cover := (.split 1 (.split 2 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 7, 8, 6],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)) (.split 2 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 7, 6, 4],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 7, 8, 6],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)))

theorem hit146 : Blocked catalogue pc146 :=
  Cover.sound (c := proof146) (by decide +kernel)

end DFlat.Rules

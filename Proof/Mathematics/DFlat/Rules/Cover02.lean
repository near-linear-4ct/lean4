import DFlat.Structure.Catalogue
import DFlat.Rules.Cases

namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def proof149 : Cover := (.split 2 (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)) (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 7, 8, 6],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 3, 2, 4, 1],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)))

theorem hit149 : Blocked catalogue pc149 :=
  Cover.sound (c := proof149) (by decide +kernel)


noncomputable def proof152 : Cover := (.split 2 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 4, 7, 8, 6],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩))

theorem hit152 : Blocked catalogue pc152 :=
  Cover.sound (c := proof152) (by decide +kernel)


noncomputable def proof155 : Cover := (.split 1 (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 7, 4, 1, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 7, 4, 1, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)) (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 7, 6, 4],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 3, 2],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)))

theorem hit155 : Blocked catalogue pc155 :=
  Cover.sound (c := proof155) (by decide +kernel)


noncomputable def proof158 : Cover := (.split 1 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 7, 4, 1, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 2, 7, 6, 4],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩))

theorem hit158 : Blocked catalogue pc158 :=
  Cover.sound (c := proof158) (by decide +kernel)


noncomputable def proof161 : Cover := (.split 6 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 7, 4, 1, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 7, 4, 1, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩))

theorem hit161 : Blocked catalogue pc161 :=
  Cover.sound (c := proof161) (by decide +kernel)


noncomputable def proof162 : Cover := (.leaf 2 ⟨[0, 0, 5, 0, 0, 0, 0, 0, 7, 2, 4, 6, 8, 3, 1],[[6, 10, 11, 12, 5], [7, 13, 14, 10, 6], [11, 8, 6, 9, 14, 2], [3, 12, 8, 10, 2], [4, 5, 8, 11, 3], [1, 14, 9, 7, 0], [2, 10, 9, 13, 1]]⟩)

theorem hit162 : Blocked catalogue pc162 :=
  Cover.sound (c := proof162) (by decide +kernel)


noncomputable def proof163 : Cover := (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 7, 4, 1, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)

theorem hit163 : Blocked catalogue pc163 :=
  Cover.sound (c := proof163) (by decide +kernel)


noncomputable def proof164 : Cover := (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 7, 4, 1, 2],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩)

theorem hit164 : Blocked catalogue pc164 :=
  Cover.sound (c := proof164) (by decide +kernel)

end DFlat.Rules

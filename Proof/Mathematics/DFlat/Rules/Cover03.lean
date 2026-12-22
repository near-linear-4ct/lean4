import DFlat.Structure.Catalogue
import DFlat.Rules.Cases

namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def proof196 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 9, 6, 7, 8],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hit196 : Blocked catalogue pc196 :=
  Cover.sound (c := proof196) (by decide +kernel)


noncomputable def proof228 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 7, 6, 9, 8],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hit228 : Blocked catalogue pc228 :=
  Cover.sound (c := proof228) (by decide +kernel)


noncomputable def proof244 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hit244 : Blocked catalogue pc244 :=
  Cover.sound (c := proof244) (by decide +kernel)


noncomputable def proof276 : Cover := (.leaf 5 ⟨[0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 3, 2, 1, 9, 6, 7],[[3, 14, 15, 7, 12, 11], [4, 11, 12, 6, 5], [3, 9, 12, 10, 4], [6, 10, 11, 9, 7], [0, 8, 15, 14, 1], [1, 13, 15, 9, 3, 2], [7, 9, 14, 13, 8]]⟩)

theorem hit276 : Blocked catalogue pc276 :=
  Cover.sound (c := proof276) (by decide +kernel)


noncomputable def proof292 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hit292 : Blocked catalogue pc292 :=
  Cover.sound (c := proof292) (by decide +kernel)


noncomputable def proof324 : Cover := (.leaf 5 ⟨[0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 3, 2, 1, 9, 6, 7],[[11, 12, 7, 15, 14, 3], [5, 6, 12, 11, 4], [4, 10, 12, 9, 3], [7, 9, 11, 10, 6], [1, 14, 15, 8, 0], [2, 3, 9, 15, 13, 1], [8, 13, 14, 9, 7]]⟩)

theorem hit324 : Blocked catalogue pc324 :=
  Cover.sound (c := proof324) (by decide +kernel)


noncomputable def proof340 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 3],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem hit340 : Blocked catalogue pc340 :=
  Cover.sound (c := proof340) (by decide +kernel)


noncomputable def proof356 : Cover := (.leaf 10 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5, 1, 4, 2, 10, 7, 8],[[11, 13, 8, 16, 15, 3], [4, 5, 12, 13, 10, 3], [6, 7, 13, 11, 5], [8, 10, 11, 12, 7], [1, 15, 16, 9, 0], [2, 3, 10, 16, 14, 1], [9, 14, 15, 10, 8]]⟩)

theorem hit356 : Blocked catalogue pc356 :=
  Cover.sound (c := proof356) (by decide +kernel)

end DFlat.Rules

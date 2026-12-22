import DFlat.Structure.Catalogue
import DFlat.Rules.Cases

namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def proof829 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 11, 4, 1, 5, 3],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit829 : Blocked catalogue pc829 :=
  Cover.sound (c := proof829) (by decide +kernel)


noncomputable def proof865 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 5, 11],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit865 : Blocked catalogue pc865 :=
  Cover.sound (c := proof865) (by decide +kernel)


noncomputable def proof883 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 4, 5, 11],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit883 : Blocked catalogue pc883 :=
  Cover.sound (c := proof883) (by decide +kernel)


noncomputable def proof891 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 3, 4, 10],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit891 : Blocked catalogue pc891 :=
  Cover.sound (c := proof891) (by decide +kernel)


noncomputable def proof895 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 4, 5, 11],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit895 : Blocked catalogue pc895 :=
  Cover.sound (c := proof895) (by decide +kernel)


noncomputable def proof897 : Cover := (.leaf 50 ⟨[0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 1, 9, 10, 8, 2, 6, 4, 3],[[6, 14, 17, 8, 7], [1, 12, 16, 15, 13, 2], [0, 9, 16, 11, 1], [2, 11, 15, 4, 3], [5, 16, 17, 10, 6], [4, 13, 11, 16, 5], [5, 15, 11, 12, 9, 17, 14], [8, 10, 14, 16, 9]]⟩)

theorem hit897 : Blocked catalogue pc897 :=
  Cover.sound (c := proof897) (by decide +kernel)


noncomputable def proof898 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 4, 5, 11],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit898 : Blocked catalogue pc898 :=
  Cover.sound (c := proof898) (by decide +kernel)


noncomputable def proof899 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 4, 5, 11],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit899 : Blocked catalogue pc899 :=
  Cover.sound (c := proof899) (by decide +kernel)

end DFlat.Rules

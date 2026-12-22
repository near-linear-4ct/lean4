import DFlat.Structure.Catalogue
import DFlat.Rules.Cases

namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def proof603 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 7, 2, 4, 6],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit603 : Blocked catalogue pc603 :=
  Cover.sound (c := proof603) (by decide +kernel)


noncomputable def proof635 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 6, 1, 7, 4, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit635 : Blocked catalogue pc635 :=
  Cover.sound (c := proof635) (by decide +kernel)


noncomputable def proof795 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 11, 3, 1, 5, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit795 : Blocked catalogue pc795 :=
  Cover.sound (c := proof795) (by decide +kernel)


noncomputable def proof813 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 10, 3, 1, 4, 2],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit813 : Blocked catalogue pc813 :=
  Cover.sound (c := proof813) (by decide +kernel)


noncomputable def proof821 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 11, 4, 1, 5, 3],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit821 : Blocked catalogue pc821 :=
  Cover.sound (c := proof821) (by decide +kernel)


noncomputable def proof825 : Cover := (.leaf 50 ⟨[0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 1, 9, 10, 8, 2, 6, 4, 3],[[7, 8, 17, 14, 6], [2, 13, 15, 16, 12, 1], [1, 11, 16, 9, 0], [3, 4, 15, 11, 2], [6, 10, 17, 16, 5], [5, 16, 11, 13, 4], [14, 17, 9, 12, 11, 15, 5], [9, 16, 14, 10, 8]]⟩)

theorem hit825 : Blocked catalogue pc825 :=
  Cover.sound (c := proof825) (by decide +kernel)


noncomputable def proof827 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 11, 4, 1, 5, 3],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit827 : Blocked catalogue pc827 :=
  Cover.sound (c := proof827) (by decide +kernel)


noncomputable def proof828 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 11, 4, 1, 5, 3],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hit828 : Blocked catalogue pc828 :=
  Cover.sound (c := proof828) (by decide +kernel)

end DFlat.Rules

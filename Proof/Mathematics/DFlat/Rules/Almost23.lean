import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive1206 : Cover := (.split 2 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 8, 5, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 8, 5, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩))

theorem hitFive1206 : Blocked catalogue pc1206 :=
  Cover.sound (c := witnessFive1206) (by decide +kernel)

theorem readyFive1206 : Ready5 catalogue pc1206 :=
  Cover.ready5 (c := witnessFive1206) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1219 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 8, 5, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1219 : Blocked catalogue pc1219 :=
  Cover.sound (c := witnessFive1219) (by decide +kernel)

theorem readyFive1219 : Ready5 catalogue pc1219 :=
  Cover.ready5 (c := witnessFive1219) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1223 : Cover := (.leaf 47 ⟨[0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 6, 1, 7, 3, 2, 4, 8],[[6, 15, 12, 8, 7], [5, 13, 14, 15, 6], [8, 10, 15, 16, 9], [3, 14, 11, 5, 4], [1, 15, 11, 13, 3, 2], [1, 16, 12, 10, 6, 11, 14], [0, 9, 12, 15, 1]]⟩)

theorem hitFive1223 : Blocked catalogue pc1223 :=
  Cover.sound (c := witnessFive1223) (by decide +kernel)

theorem readyFive1223 : Ready5 catalogue pc1223 :=
  Cover.ready5 (c := witnessFive1223) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1225 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 8, 5, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1225 : Blocked catalogue pc1225 :=
  Cover.sound (c := witnessFive1225) (by decide +kernel)

theorem readyFive1225 : Ready5 catalogue pc1225 :=
  Cover.ready5 (c := witnessFive1225) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1226 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 8, 5, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1226 : Blocked catalogue pc1226 :=
  Cover.sound (c := witnessFive1226) (by decide +kernel)

theorem readyFive1226 : Ready5 catalogue pc1226 :=
  Cover.ready5 (c := witnessFive1226) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1239 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 8, 5, 3],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1239 : Blocked catalogue pc1239 :=
  Cover.sound (c := witnessFive1239) (by decide +kernel)

theorem readyFive1239 : Ready5 catalogue pc1239 :=
  Cover.ready5 (c := witnessFive1239) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1247 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 8, 10, 9, 6, 5],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1247 : Blocked catalogue pc1247 :=
  Cover.sound (c := witnessFive1247) (by decide +kernel)

theorem readyFive1247 : Ready5 catalogue pc1247 :=
  Cover.ready5 (c := witnessFive1247) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1251 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 8, 10, 9, 6, 5],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1251 : Blocked catalogue pc1251 :=
  Cover.sound (c := witnessFive1251) (by decide +kernel)

theorem readyFive1251 : Ready5 catalogue pc1251 :=
  Cover.ready5 (c := witnessFive1251) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive1283 : Cover := (.leaf 331 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 7, 6, 3, 1, 9, 8, 2],[[5, 6, 17, 14, 4], [9, 15, 19, 16, 14, 18, 8], [4, 12, 17, 18, 13, 16, 3], [10, 11, 19, 13, 9], [2, 3, 14, 13, 19, 1], [7, 18, 14, 12, 6], [8, 13, 14, 17, 7], [1, 16, 13, 15, 11, 0]]⟩)

theorem hitFive1283 : Blocked catalogue pc1283 :=
  Cover.sound (c := witnessFive1283) (by decide +kernel)

theorem readyFive1283 : Ready5 catalogue pc1283 :=
  Cover.ready5 (c := witnessFive1283) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1287 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 9, 11, 10, 7, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1287 : Blocked catalogue pc1287 :=
  Cover.sound (c := witnessFive1287) (by decide +kernel)

theorem readyFive1287 : Ready5 catalogue pc1287 :=
  Cover.ready5 (c := witnessFive1287) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1289 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 9, 11, 10, 7, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1289 : Blocked catalogue pc1289 :=
  Cover.sound (c := witnessFive1289) (by decide +kernel)

theorem readyFive1289 : Ready5 catalogue pc1289 :=
  Cover.ready5 (c := witnessFive1289) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1290 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 9, 11, 10, 7, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1290 : Blocked catalogue pc1290 :=
  Cover.sound (c := witnessFive1290) (by decide +kernel)

theorem readyFive1290 : Ready5 catalogue pc1290 :=
  Cover.ready5 (c := witnessFive1290) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1295 : Cover := (.leaf 47 ⟨[0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 11, 5, 10, 1, 2, 7, 9],[[7, 8, 12, 15, 6], [6, 15, 14, 13, 5], [9, 16, 15, 10, 8], [4, 5, 11, 14, 3], [2, 3, 13, 11, 15, 1], [14, 11, 6, 10, 12, 16, 1], [1, 15, 12, 9, 0]]⟩)

theorem hitFive1295 : Blocked catalogue pc1295 :=
  Cover.sound (c := witnessFive1295) (by decide +kernel)

theorem readyFive1295 : Ready5 catalogue pc1295 :=
  Cover.ready5 (c := witnessFive1295) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1297 : Cover := (.leaf 47 ⟨[0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 11, 5, 10, 1, 2, 7, 9],[[7, 8, 12, 15, 6], [6, 15, 14, 13, 5], [9, 16, 15, 10, 8], [4, 5, 11, 14, 3], [2, 3, 13, 11, 15, 1], [14, 11, 6, 10, 12, 16, 1], [1, 15, 12, 9, 0]]⟩)

theorem hitFive1297 : Blocked catalogue pc1297 :=
  Cover.sound (c := witnessFive1297) (by decide +kernel)

theorem readyFive1297 : Ready5 catalogue pc1297 :=
  Cover.ready5 (c := witnessFive1297) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1298 : Cover := (.leaf 47 ⟨[0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 11, 5, 10, 1, 2, 7, 9],[[7, 8, 12, 15, 6], [6, 15, 14, 13, 5], [9, 16, 15, 10, 8], [4, 5, 11, 14, 3], [2, 3, 13, 11, 15, 1], [14, 11, 6, 10, 12, 16, 1], [1, 15, 12, 9, 0]]⟩)

theorem hitFive1298 : Blocked catalogue pc1298 :=
  Cover.sound (c := witnessFive1298) (by decide +kernel)

theorem readyFive1298 : Ready5 catalogue pc1298 :=
  Cover.ready5 (c := witnessFive1298) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1301 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 10, 12, 11, 8, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1301 : Blocked catalogue pc1301 :=
  Cover.sound (c := witnessFive1301) (by decide +kernel)

theorem readyFive1301 : Ready5 catalogue pc1301 :=
  Cover.ready5 (c := witnessFive1301) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

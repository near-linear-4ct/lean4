import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive1302 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 10, 12, 11, 8, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1302 : Blocked catalogue pc1302 :=
  Cover.sound (c := witnessFive1302) (by decide +kernel)

theorem readyFive1302 : Ready5 catalogue pc1302 :=
  Cover.ready5 (c := witnessFive1302) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1304 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 10, 12, 11, 8, 1],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1304 : Blocked catalogue pc1304 :=
  Cover.sound (c := witnessFive1304) (by decide +kernel)

theorem readyFive1304 : Ready5 catalogue pc1304 :=
  Cover.ready5 (c := witnessFive1304) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1323 : Cover := (.split 1 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 8, 4, 6],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 8, 4, 6],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩))

theorem hitFive1323 : Blocked catalogue pc1323 :=
  Cover.sound (c := witnessFive1323) (by decide +kernel)

theorem readyFive1323 : Ready5 catalogue pc1323 :=
  Cover.ready5 (c := witnessFive1323) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1331 : Cover := (.split 2 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩))

theorem hitFive1331 : Blocked catalogue pc1331 :=
  Cover.sound (c := witnessFive1331) (by decide +kernel)

theorem readyFive1331 : Ready5 catalogue pc1331 :=
  Cover.ready5 (c := witnessFive1331) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1335 : Cover := (.split 1 (.leaf 41 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 1, 3, 7, 8, 4, 6],[[5, 11, 10, 14, 4], [8, 14, 9, 11, 7], [6, 7, 10, 9, 5], [2, 13, 14, 15, 1], [3, 4, 14, 12, 2], [9, 10, 8, 15, 12, 13, 4], [1, 12, 14, 8, 0]]⟩) (.leaf 47 ⟨[0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 8, 2, 7, 3, 1, 4, 6],[[6, 15, 12, 8, 7], [5, 13, 14, 15, 6], [8, 10, 15, 16, 9], [3, 14, 11, 5, 4], [1, 15, 11, 13, 3, 2], [1, 16, 12, 10, 6, 11, 14], [0, 9, 12, 15, 1]]⟩))

theorem hitFive1335 : Blocked catalogue pc1335 :=
  Cover.sound (c := witnessFive1335) (by decide +kernel)

theorem readyFive1335 : Ready5 catalogue pc1335 :=
  Cover.ready5 (c := witnessFive1335) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1337 : Cover := (.split 2 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩))

theorem hitFive1337 : Blocked catalogue pc1337 :=
  Cover.sound (c := witnessFive1337) (by decide +kernel)

theorem readyFive1337 : Ready5 catalogue pc1337 :=
  Cover.ready5 (c := witnessFive1337) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1338 : Cover := (.split 2 (.split 3 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)) (.split 3 (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩) (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)))

theorem hitFive1338 : Blocked catalogue pc1338 :=
  Cover.sound (c := witnessFive1338) (by decide +kernel)

theorem readyFive1338 : Ready5 catalogue pc1338 :=
  Cover.ready5 (c := witnessFive1338) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1351 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1351 : Blocked catalogue pc1351 :=
  Cover.sound (c := witnessFive1351) (by decide +kernel)

theorem readyFive1351 : Ready5 catalogue pc1351 :=
  Cover.ready5 (c := witnessFive1351) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

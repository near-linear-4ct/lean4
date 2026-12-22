import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive1355 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1355 : Blocked catalogue pc1355 :=
  Cover.sound (c := witnessFive1355) (by decide +kernel)

theorem readyFive1355 : Ready5 catalogue pc1355 :=
  Cover.ready5 (c := witnessFive1355) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1357 : Cover := (.leaf 47 ⟨[0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 6, 1, 7, 3, 2, 4, 8],[[7, 8, 12, 15, 6], [6, 15, 14, 13, 5], [9, 16, 15, 10, 8], [4, 5, 11, 14, 3], [2, 3, 13, 11, 15, 1], [14, 11, 6, 10, 12, 16, 1], [1, 15, 12, 9, 0]]⟩)

theorem hitFive1357 : Blocked catalogue pc1357 :=
  Cover.sound (c := witnessFive1357) (by decide +kernel)

theorem readyFive1357 : Ready5 catalogue pc1357 :=
  Cover.ready5 (c := witnessFive1357) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1358 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1358 : Blocked catalogue pc1358 :=
  Cover.sound (c := witnessFive1358) (by decide +kernel)

theorem readyFive1358 : Ready5 catalogue pc1358 :=
  Cover.ready5 (c := witnessFive1358) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1371 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 9, 5, 7],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1371 : Blocked catalogue pc1371 :=
  Cover.sound (c := witnessFive1371) (by decide +kernel)

theorem readyFive1371 : Ready5 catalogue pc1371 :=
  Cover.ready5 (c := witnessFive1371) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1379 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 10, 6, 8],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1379 : Blocked catalogue pc1379 :=
  Cover.sound (c := witnessFive1379) (by decide +kernel)

theorem readyFive1379 : Ready5 catalogue pc1379 :=
  Cover.ready5 (c := witnessFive1379) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1383 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 10, 6, 8],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1383 : Blocked catalogue pc1383 :=
  Cover.sound (c := witnessFive1383) (by decide +kernel)

theorem readyFive1383 : Ready5 catalogue pc1383 :=
  Cover.ready5 (c := witnessFive1383) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1385 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 10, 6, 8],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1385 : Blocked catalogue pc1385 :=
  Cover.sound (c := witnessFive1385) (by decide +kernel)

theorem readyFive1385 : Ready5 catalogue pc1385 :=
  Cover.ready5 (c := witnessFive1385) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1386 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 10, 6, 8],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1386 : Blocked catalogue pc1386 :=
  Cover.sound (c := witnessFive1386) (by decide +kernel)

theorem readyFive1386 : Ready5 catalogue pc1386 :=
  Cover.ready5 (c := witnessFive1386) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

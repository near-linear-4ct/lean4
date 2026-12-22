import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive1391 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 10, 6, 8],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1391 : Blocked catalogue pc1391 :=
  Cover.sound (c := witnessFive1391) (by decide +kernel)

theorem readyFive1391 : Ready5 catalogue pc1391 :=
  Cover.ready5 (c := witnessFive1391) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1393 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 10, 6, 8],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1393 : Blocked catalogue pc1393 :=
  Cover.sound (c := witnessFive1393) (by decide +kernel)

theorem readyFive1393 : Ready5 catalogue pc1393 :=
  Cover.ready5 (c := witnessFive1393) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1394 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 10, 6, 8],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1394 : Blocked catalogue pc1394 :=
  Cover.sound (c := witnessFive1394) (by decide +kernel)

theorem readyFive1394 : Ready5 catalogue pc1394 :=
  Cover.ready5 (c := witnessFive1394) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1397 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 10, 6, 8],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1397 : Blocked catalogue pc1397 :=
  Cover.sound (c := witnessFive1397) (by decide +kernel)

theorem readyFive1397 : Ready5 catalogue pc1397 :=
  Cover.ready5 (c := witnessFive1397) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1398 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 10, 6, 8],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1398 : Blocked catalogue pc1398 :=
  Cover.sound (c := witnessFive1398) (by decide +kernel)

theorem readyFive1398 : Ready5 catalogue pc1398 :=
  Cover.ready5 (c := witnessFive1398) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1400 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 10, 6, 8],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1400 : Blocked catalogue pc1400 :=
  Cover.sound (c := witnessFive1400) (by decide +kernel)

theorem readyFive1400 : Ready5 catalogue pc1400 :=
  Cover.ready5 (c := witnessFive1400) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1415 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 11, 7, 9],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1415 : Blocked catalogue pc1415 :=
  Cover.sound (c := witnessFive1415) (by decide +kernel)

theorem readyFive1415 : Ready5 catalogue pc1415 :=
  Cover.ready5 (c := witnessFive1415) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1419 : Cover := (.leaf 331 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 7, 6, 3, 1, 9, 8, 2],[[4, 14, 17, 6, 5], [8, 18, 14, 16, 19, 15, 9], [3, 16, 13, 18, 17, 12, 4], [9, 13, 19, 11, 10], [1, 19, 13, 14, 3, 2], [6, 12, 14, 18, 7], [7, 17, 14, 13, 8], [0, 11, 15, 13, 16, 1]]⟩)

theorem hitFive1419 : Blocked catalogue pc1419 :=
  Cover.sound (c := witnessFive1419) (by decide +kernel)

theorem readyFive1419 : Ready5 catalogue pc1419 :=
  Cover.ready5 (c := witnessFive1419) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive1583 : Cover := (.leaf 47 ⟨[0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 2, 7, 3, 1, 8, 5, 10],[[6, 15, 12, 8, 7], [5, 13, 14, 15, 6], [8, 10, 15, 16, 9], [3, 14, 11, 5, 4], [1, 15, 11, 13, 3, 2], [1, 16, 12, 10, 6, 11, 14], [0, 9, 12, 15, 1]]⟩)

theorem hitFive1583 : Blocked catalogue pc1583 :=
  Cover.sound (c := witnessFive1583) (by decide +kernel)

theorem readyFive1583 : Ready5 catalogue pc1583 :=
  Cover.ready5 (c := witnessFive1583) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1584 : Cover := (.leaf 47 ⟨[0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 2, 7, 3, 1, 8, 5, 10],[[6, 15, 12, 8, 7], [5, 13, 14, 15, 6], [8, 10, 15, 16, 9], [3, 14, 11, 5, 4], [1, 15, 11, 13, 3, 2], [1, 16, 12, 10, 6, 11, 14], [0, 9, 12, 15, 1]]⟩)

theorem hitFive1584 : Blocked catalogue pc1584 :=
  Cover.sound (c := witnessFive1584) (by decide +kernel)

theorem readyFive1584 : Ready5 catalogue pc1584 :=
  Cover.ready5 (c := witnessFive1584) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

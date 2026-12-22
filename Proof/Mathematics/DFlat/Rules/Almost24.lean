import DFlat.Structure.Catalogue
import DFlat.Rules.MarkedFive
namespace DFlat.Rules
open Structure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def witnessFive1253 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 8, 10, 9, 6, 5],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1253 : Blocked catalogue pc1253 :=
  Cover.sound (c := witnessFive1253) (by decide +kernel)

theorem readyFive1253 : Ready5 catalogue pc1253 :=
  Cover.ready5 (c := witnessFive1253) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1254 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 8, 10, 9, 6, 5],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1254 : Blocked catalogue pc1254 :=
  Cover.sound (c := witnessFive1254) (by decide +kernel)

theorem readyFive1254 : Ready5 catalogue pc1254 :=
  Cover.ready5 (c := witnessFive1254) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1259 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 8, 10, 9, 6, 5],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1259 : Blocked catalogue pc1259 :=
  Cover.sound (c := witnessFive1259) (by decide +kernel)

theorem readyFive1259 : Ready5 catalogue pc1259 :=
  Cover.ready5 (c := witnessFive1259) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1261 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 8, 10, 9, 6, 5],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1261 : Blocked catalogue pc1261 :=
  Cover.sound (c := witnessFive1261) (by decide +kernel)

theorem readyFive1261 : Ready5 catalogue pc1261 :=
  Cover.ready5 (c := witnessFive1261) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1262 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 8, 10, 9, 6, 5],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1262 : Blocked catalogue pc1262 :=
  Cover.sound (c := witnessFive1262) (by decide +kernel)

theorem readyFive1262 : Ready5 catalogue pc1262 :=
  Cover.ready5 (c := witnessFive1262) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1265 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 8, 10, 9, 6, 5],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1265 : Blocked catalogue pc1265 :=
  Cover.sound (c := witnessFive1265) (by decide +kernel)

theorem readyFive1265 : Ready5 catalogue pc1265 :=
  Cover.ready5 (c := witnessFive1265) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1266 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 8, 10, 9, 6, 5],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1266 : Blocked catalogue pc1266 :=
  Cover.sound (c := witnessFive1266) (by decide +kernel)

theorem readyFive1266 : Ready5 catalogue pc1266 :=
  Cover.ready5 (c := witnessFive1266) (by decide +kernel) (by decide +kernel)


noncomputable def witnessFive1268 : Cover := (.leaf 40 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 8, 10, 9, 6, 5],[[4, 5, 11, 10, 3], [2, 10, 11, 12, 1], [3, 8, 11, 9, 2], [6, 7, 12, 9, 10, 8, 5], [1, 9, 11, 7, 0]]⟩)

theorem hitFive1268 : Blocked catalogue pc1268 :=
  Cover.sound (c := witnessFive1268) (by decide +kernel)

theorem readyFive1268 : Ready5 catalogue pc1268 :=
  Cover.ready5 (c := witnessFive1268) (by decide +kernel) (by decide +kernel)

end DFlat.Rules

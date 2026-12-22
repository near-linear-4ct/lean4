import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_267 : Items := [
  ([5,5,8,7,8,7,7,6],[],[]),
  ([5,5,8,7,8,7,7,7],[],[]),
  ([5,5,8,7,8,7,7,8],[],[]),
  ([5,5,8,7,8,7,8,6],[],[]),
  ([5,5,8,7,8,7,8,7],[],[]),
  ([5,5,8,7,8,7,8,8],[],[]),
  ([5,5,8,7,8,8,5,6],unpack 3 84575,[]),
  ([5,5,8,7,8,8,5,7],[],[]),
  ([5,5,8,7,8,8,5,8],[],[]),
  ([5,5,8,7,8,8,6,6],[],[]),
  ([5,5,8,7,8,8,6,7],[],[]),
  ([5,5,8,7,8,8,6,8],[],[]),
  ([5,5,8,7,8,8,7,6],[],[]),
  ([5,5,8,7,8,8,7,7],[],[]),
  ([5,5,8,7,8,8,7,8],[],[]),
  ([5,5,8,7,8,8,8,6],[],[]),
  ([5,5,8,7,8,8,8,7],[],[]),
  ([5,5,8,7,8,8,8,8],[],[]),
  ([5,5,8,8,5,5,8,8],unpack 3 53855,[]),
  ([5,5,8,8,5,6,5,6],unpack 30 1202699881921193186733482302710432791999150259731186412838267772918097852320351,[]),
  ([5,5,8,8,5,6,5,7],unpack 86 108228107738807541620459574907269840737853506543747369560697240970101785197492608686781720414283179825795814473872179443037557430397990652096283753538439292716468136873694561186279405058224018729358465312055423718651024605991488095,[]),
  ([5,5,8,8,5,6,5,8],unpack 37 11033927727036351349803416112310573508632903887254387297350207660059936120295818932596666343180895,[])]

private theorem k8_267_0 : Single.inspectRequests (items8_267.drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa54125,
  0x0] = true := by decide +kernel

private theorem k8_267_8 : Single.inspectRequests (items8_267.drop 8) [
  0x0,
  0x3d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_267_16 : Single.inspectRequests (items8_267.drop 16) [
  0x0,
  0x0,
  0xa5293525,
  0xaf422600ad31ae813600a62900ad31ae8136ac42250000ae8136a899a726a52541aa3da939ab35,
  0xaa8131360000000000003d9daa81313699a74126000000009d99a74126000000003e99a74126ab3681af3d3a00b83d000000999db83da74126000000b642999db83dae4131a8813500b03ead41ac3d0000b5429db03eac3dad4135a9813900003d00b23db49d42a629000000b49d42ba3d81a6290000b49d42b93da629aa8131360000990000bb3e99b49d420000990000bb3e99b49d42ab3681af3d3aa5410000a62931000000a629b79d313e99b342b83da881a5413500b03eb142ac3d000000bc716da62931b03eb142ac3d35a981a5413925,
  0xae3a3d410000ac3d41a8813500a981000000a7412631a8813500a981ab413d39000000aa3a36810000a62931a8813500a629000000ad716d31a62935a98139a54125] = true := by decide +kernel

theorem solved8_267 : Checked items8_267 :=
  Single.advanceRequests k8_267_0 (
  Single.advanceRequests k8_267_8 (
  Single.advanceRequests k8_267_16 (
  Single.stop)))
end DFlat.Flat

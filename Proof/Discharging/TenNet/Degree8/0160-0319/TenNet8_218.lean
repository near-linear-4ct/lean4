import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_6

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_218_0 : manyTenRequests ledger ((pack8_218.zip asks8_218).drop 0) [
  0x0,
  0x250029000029a52541,
  0x41250000250000264129,
  0x0,
  0x0,
  0x5d3d00005d00005da9993d410000aa99420000ac422a5da541250000ab5d41a8a625a7a525412629,
  0x5d250000a5252629,
  0x29,
  0x0,
  0xa7993e00a7993d41000000a8993e4200005d3da54125000000a799413d00003d0000a5253ea6a5253d412629,
  0x29,
  0x0,
  0x0,
  0x99422500002529000029a52541,
  0x29,
  0x0,
  0x0,
  0x41,
  0x29,
  0x0,
  0x0,
  0x0,
  0x29,
  0x0,
  0x0,
  0xa6993d4100005da54125000000a525412629,
  0x29,
  0x0,
  0x0,
  0x3d4100a54125000000003d412629,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_218 : Complete ledger (pack8_218.zip asks8_218) :=
    (severalTenRequests k8_218_0
    (endOf ledger))
end DFlat.Cartwheel

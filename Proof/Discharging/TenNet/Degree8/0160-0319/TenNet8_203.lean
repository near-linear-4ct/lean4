import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_6

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_203_0 : manyTenRequests ledger ((pack8_203.zip asks8_203).drop 0) [
  0x5d422500002529000029a52541,
  0x41000041250000250000264129,
  0x29,
  0x29,
  0xa9995d3d0000aa995d00000000a726392a5da9993d410000ab99420000ab994200ad3dae422a5da541250000af3d5d0000a9993dac5d41a8a625a7a525412629,
  0xa5412a5d250000a6252629,
  0x2500002529,
  0x0,
  0x3d0000a8993e00005da8993d41000000a9993e420000aa2a5d3da54125000000a899413e0000a899413d0000a6254200a6253d00a7a5253ea7a5253d412629,
  0x2500002629,
  0x0,
  0x0,
  0x3d0099422500a6252900009900002629a52541,
  0x29,
  0x0,
  0x0,
  0x2541,
  0x29,
  0x0,
  0x0,
  0x41,
  0x29,
  0x0,
  0x0,
  0xa8993d41000000aa422a5da541250000a95d4100a625a7a525412629,
  0x2500002629,
  0x29,
  0x0,
  0xa6993d4100003da5412500003d000000a5253e00a5253d412629,
  0x29,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_203 : Complete ledger (pack8_203.zip asks8_203) :=
    (severalTenRequests k8_203_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_6

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_206_0 : manyTenRequests ledger ((pack8_206.zip asks8_206).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa8993d41000000aa422a5da541250000a95d4100a625a7a525412629,
  0x2500002629,
  0x29,
  0x0,
  0xa6993d4100003da5412500003d000000a5253e00a5253d412629,
  0x29,
  0x0,
  0x0,
  0x250029000029a52541,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa6993d4100005da54125000000a525412629,
  0x29,
  0x0,
  0x0,
  0x3d4100a54125000000003d412629,
  0x0] = true := by decide +kernel

theorem verified8_206 : Complete ledger (pack8_206.zip asks8_206) :=
    (severalTenRequests k8_206_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_17

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_573_0 : manyTenRequests ledger ((pack8_573.zip asks8_573).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x3125,
  0x25,
  0x0,
  0xa599000000759a000000a5999a753125413e00000031250000007525000000a599257531413d,
  0x0,
  0x0,
  0x0,
  0x3141250000000000312541913d,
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
  0x0,
  0x3e8d91a739a551a6992541,
  0x913d4126000000913d000000008d3e91000000008d3e919d0000009d99a5913d4125,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_573 : Complete ledger (pack8_573.zip asks8_573) :=
    (severalTenRequests k8_573_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_20

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_641_0 : manyTenRequests ledger ((pack8_641.zip asks8_641).drop 0) [
  0x0,
  0x0,
  0xa54125393500000000a541393525000035000000a5413935256d31,
  0x31000025000000006d31413d39,
  0x31,
  0x6d312500a6990000a6996d310000a6990000a98d39a6996d9a000000a98d39a6999a000000aa8ea98d39a6999a6d3125413e0000006d2500a69900a6990000003532a6996d25410000a69900a551a6992541000000a799422500a69900a89aa551a69925416d313d,
  0x31,
  0x0,
  0x0,
  0x913d00003d000000913d6d31,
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
  0x3125,
  0x25,
  0x0,
  0x310000006d9a000000a5999a6d3125413e000000006d254100000000a59925416d313d,
  0x0,
  0x0,
  0x0,
  0x3d0000003d6d31,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_641 : Complete ledger (pack8_641.zip asks8_641) :=
    (severalTenRequests k8_641_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_30

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_974_0 : manyTenRequests ledger ((pack8_974.zip asks8_974).drop 0) [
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
  0xa7993d39413e00000000aa8d3a353d000000a8818d3e0000a581ad8d3e3500ab81a68da9353d390000a7993d000000a8818da7993e00a68dab81a7993d390000ae9aa7993e0000ac81aa8d3aa7993d00a58100ae9aa581a799ad8d3ea93d39354136,
  0xa5813539,
  0x0,
  0x0,
  0xa58139a69925354136,
  0x8d39,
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
  0xa599413e0000a599413d,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_974 : Complete ledger (pack8_974.zip asks8_974) :=
    (severalTenRequests k8_974_0
    (endOf ledger))
end DFlat.Cartwheel

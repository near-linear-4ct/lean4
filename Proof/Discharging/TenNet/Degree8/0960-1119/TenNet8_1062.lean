import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_33

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1062_0 : manyTenRequests ledger ((pack8_1062.zip asks8_1062).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x3d000000ab8d3e3500a68da8353d3900003d0000a7993e00aa81a7993d390000a7993e0000a98d3aa7993d0000a581a799ab8d3ea83d39354136,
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
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1062 : Complete ledger (pack8_1062.zip asks8_1062) :=
    (severalTenRequests k8_1062_0
    (endOf ledger))
end DFlat.Cartwheel

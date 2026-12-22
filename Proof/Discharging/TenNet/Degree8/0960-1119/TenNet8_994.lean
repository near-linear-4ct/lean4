import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_31

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_994_0 : manyTenRequests ledger ((pack8_994.zip asks8_994).drop 0) [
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
  0x612d413e000000612d3d,
  0x0,
  0x0,
  0x0,
  0x2d,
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
  0x2d413e00002d3d,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_994 : Complete ledger (pack8_994.zip asks8_994) :=
    (severalTenRequests k8_994_0
    (endOf ledger))
end DFlat.Cartwheel

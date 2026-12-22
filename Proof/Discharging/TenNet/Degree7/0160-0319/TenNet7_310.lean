import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_9

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_310_0 : manyTenRequests ledger ((pack7_310.zip asks7_310).drop 0) [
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
  0x21,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x4921,
  0x0,
  0x8900003935] = true := by decide +kernel

theorem verified7_310 : Complete ledger (pack7_310.zip asks7_310) :=
    (severalTenRequests k7_310_0
    (endOf ledger))
end DFlat.Cartwheel

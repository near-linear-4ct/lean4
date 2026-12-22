import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_9

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_307_0 : manyTenRequests ledger ((pack7_307.zip asks7_307).drop 0) [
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
  0x893900003900000089396d2d00002d0000002d89390000006d2d00002d0000006d2d89394921,
  0x4921,
  0x21,
  0x893900003900000089396d2d00002d0000002d89390000006d2d00002d0000006d2d89394921,
  0x4921,
  0x21,
  0x0,
  0x0,
  0x4921,
  0x0,
  0x0,
  0x4921,
  0x0,
  0x0,
  0x4921,
  0x0,
  0x0,
  0x0,
  0x0,
  0x21,
  0x0,
  0x0] = true := by decide +kernel

theorem verified7_307 : Complete ledger (pack7_307.zip asks7_307) :=
    (severalTenRequests k7_307_0
    (endOf ledger))
end DFlat.Cartwheel

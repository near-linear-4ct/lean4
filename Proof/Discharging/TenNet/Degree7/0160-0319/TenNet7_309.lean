import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_9

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_309_0 : manyTenRequests ledger ((pack7_309.zip asks7_309).drop 0) [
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
  0x4921,
  0x0,
  0x0,
  0x21,
  0x0,
  0x0,
  0x4921,
  0x0,
  0x8900003935,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified7_309 : Complete ledger (pack7_309.zip asks7_309) :=
    (severalTenRequests k7_309_0
    (endOf ledger))
end DFlat.Cartwheel

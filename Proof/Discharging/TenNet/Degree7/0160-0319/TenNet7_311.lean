import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_9

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_311_0 : manyTenRequests ledger ((pack7_311.zip asks7_311).drop 0) [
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
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x39000000396d2d000000893900002d0000002d89394921,
  0x21] = true := by decide +kernel

theorem verified7_311 : Complete ledger (pack7_311.zip asks7_311) :=
    (severalTenRequests k7_311_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_9

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_304_0 : manyTenRequests ledger ((pack7_304.zip asks7_304).drop 0) [
  0x490029,
  0x490029,
  0x25,
  0x0,
  0x4900002125,
  0x0,
  0x0,
  0x4900002125,
  0x0,
  0x0,
  0x4900002125,
  0x0,
  0x0,
  0x25,
  0x0,
  0x4900002125,
  0x0,
  0x0,
  0x4900002125,
  0x0,
  0x0,
  0x4900002125,
  0x0,
  0x0,
  0x7931,
  0x31,
  0x8939,
  0x0,
  0x0,
  0x39,
  0x0,
  0x0] = true := by decide +kernel

theorem verified7_304 : Complete ledger (pack7_304.zip asks7_304) :=
    (severalTenRequests k7_304_0
    (endOf ledger))
end DFlat.Cartwheel

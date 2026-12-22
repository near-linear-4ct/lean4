import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_9

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_300_0 : manyTenRequests ledger ((pack7_300.zip asks7_300).drop 0) [
  0x0,
  0x0,
  0x8939,
  0x0,
  0x0,
  0x71000000000000a539358d89857131,
  0x31,
  0x310089000000893935,
  0x0,
  0x0,
  0x39,
  0x0,
  0x0,
  0x39,
  0x0,
  0x0,
  0x0,
  0x0,
  0x89,
  0x0,
  0x0,
  0x39,
  0x0,
  0x0,
  0x39,
  0x0,
  0x0,
  0x0,
  0x0,
  0x89,
  0x0,
  0x0] = true := by decide +kernel

theorem verified7_300 : Complete ledger (pack7_300.zip asks7_300) :=
    (severalTenRequests k7_300_0
    (endOf ledger))
end DFlat.Cartwheel

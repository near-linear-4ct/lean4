import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_10

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_333_0 : manyTenRequests ledger ((pack7_333.zip asks7_333).drop 0) [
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
  0x890031,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified7_333 : Complete ledger (pack7_333.zip asks7_333) :=
    (severalTenRequests k7_333_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_7

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_229_0 : manyTenRequests ledger ((pack7_229.zip asks7_229).drop 0) [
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
  0xa58539360000a5853935,
  0x0,
  0x0,
  0x0,
  0x35000000007939357d,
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
  0x39,
  0x0,
  0x0] = true := by decide +kernel

theorem verified7_229 : Complete ledger (pack7_229.zip asks7_229) :=
    (severalTenRequests k7_229_0
    (endOf ledger))
end DFlat.Cartwheel

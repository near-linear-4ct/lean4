import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_7

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_238_0 : manyTenRequests ledger ((pack7_238.zip asks7_238).drop 0) [
  0x710000000000007936a6353a890000a73585a589397131,
  0x0,
  0x0,
  0x313500000079357d39,
  0x890035,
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
  0xa8792186a58539360000a63a8500a786a5853935,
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
  0x0] = true := by decide +kernel

theorem verified7_238 : Complete ledger (pack7_238.zip asks7_238) :=
    (severalTenRequests k7_238_0
    (endOf ledger))
end DFlat.Cartwheel

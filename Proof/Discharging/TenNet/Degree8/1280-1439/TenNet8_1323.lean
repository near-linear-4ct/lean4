import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_41

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1323_0 : manyTenRequests ledger ((pack8_1323.zip asks8_1323).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x31000000009d6d3141,
  0x0,
  0x0,
  0x6d3141,
  0x0,
  0x0,
  0x6d3126,
  0x0,
  0x0,
  0x9d0081000000312600000031813539,
  0x0,
  0x0,
  0x9d41,
  0x0,
  0x0,
  0x9d41,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1323 : Complete ledger (pack8_1323.zip asks8_1323) :=
    (severalTenRequests k8_1323_0
    (endOf ledger))
end DFlat.Cartwheel

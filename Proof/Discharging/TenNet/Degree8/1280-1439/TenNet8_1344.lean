import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_42

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1344_0 : manyTenRequests ledger ((pack8_1344.zip asks8_1344).drop 0) [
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
  0x3141,
  0x0,
  0x0,
  0x3126,
  0x0,
  0x0,
  0x9d0081000000813539,
  0x0,
  0x0,
  0x41,
  0x0] = true := by decide +kernel

theorem verified8_1344 : Complete ledger (pack8_1344.zip asks8_1344) :=
    (severalTenRequests k8_1344_0
    (endOf ledger))
end DFlat.Cartwheel

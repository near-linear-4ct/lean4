import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_40

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1307_0 : manyTenRequests ledger ((pack8_1307.zip asks8_1307).drop 0) [
  0x0,
  0x9d0081000000000035265d2939,
  0x0,
  0x0,
  0x4129,
  0x0,
  0x0,
  0x4129,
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
  0x0] = true := by decide +kernel

theorem verified8_1307 : Complete ledger (pack8_1307.zip asks8_1307) :=
    (severalTenRequests k8_1307_0
    (endOf ledger))
end DFlat.Cartwheel

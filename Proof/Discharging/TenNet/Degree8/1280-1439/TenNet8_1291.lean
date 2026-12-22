import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_40

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1291_0 : manyTenRequests ledger ((pack8_1291.zip asks8_1291).drop 0) [
  0x35,
  0x9d41,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0xa5512925,
  0x0,
  0x0,
  0x9d0039,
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

theorem verified8_1291 : Complete ledger (pack8_1291.zip asks8_1291) :=
    (severalTenRequests k8_1291_0
    (endOf ledger))
end DFlat.Cartwheel

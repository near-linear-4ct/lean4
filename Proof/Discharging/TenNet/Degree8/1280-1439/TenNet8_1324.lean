import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_41

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1324_0 : manyTenRequests ledger ((pack8_1324.zip asks8_1324).drop 0) [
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
  0x9d412526,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x35,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1324 : Complete ledger (pack8_1324.zip asks8_1324) :=
    (severalTenRequests k8_1324_0
    (endOf ledger))
end DFlat.Cartwheel

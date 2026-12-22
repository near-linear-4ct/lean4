import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_36

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1173_0 : manyTenRequests ledger ((pack8_1173.zip asks8_1173).drop 0) [
  0x612d,
  0x0,
  0x0,
  0x9100750000002d410000002d753135,
  0x3500750039,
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
  0x2da599413e00002d00002da599413d,
  0x0,
  0x0,
  0x0,
  0x913d,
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
  0xa599413e0000a599413d] = true := by decide +kernel

theorem verified8_1173 : Complete ledger (pack8_1173.zip asks8_1173) :=
    (severalTenRequests k8_1173_0
    (endOf ledger))
end DFlat.Cartwheel

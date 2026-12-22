import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_31

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1002_0 : manyTenRequests ledger ((pack8_1002.zip asks8_1002).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x2d000000612da599413e000000612d000000612da599413d,
  0x0,
  0x0,
  0x0,
  0x2d000000002d41913d,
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
  0x2da599413e00002d00002da599413d,
  0x0,
  0x0,
  0x0,
  0x2d000000002d41913d,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1002 : Complete ledger (pack8_1002.zip asks8_1002) :=
    (severalTenRequests k8_1002_0
    (endOf ledger))
end DFlat.Cartwheel

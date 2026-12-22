import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_43

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1380_0 : manyTenRequests ledger ((pack8_1380.zip asks8_1380).drop 0) [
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
  0x51002d,
  0x51002d,
  0x51002d,
  0x0,
  0x0,
  0x51002d,
  0x0,
  0x0,
  0x69,
  0x69,
  0x81000051002d00002d8169,
  0x69,
  0x69,
  0x69,
  0x0,
  0x0,
  0x69,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1380 : Complete ledger (pack8_1380.zip asks8_1380) :=
    (severalTenRequests k8_1380_0
    (endOf ledger))
end DFlat.Cartwheel

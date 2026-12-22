import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_36

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1153_0 : manyTenRequests ledger ((pack8_1153.zip asks8_1153).drop 0) [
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
  0x7900000000a53d39417935,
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

theorem verified8_1153 : Complete ledger (pack8_1153.zip asks8_1153) :=
    (severalTenRequests k8_1153_0
    (endOf ledger))
end DFlat.Cartwheel

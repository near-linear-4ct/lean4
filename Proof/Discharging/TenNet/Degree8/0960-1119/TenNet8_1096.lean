import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_34

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1096_0 : manyTenRequests ledger ((pack8_1096.zip asks8_1096).drop 0) [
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
  0xa5993d39413500000000a63d39413579,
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
  0x850035,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1096 : Complete ledger (pack8_1096.zip asks8_1096) :=
    (severalTenRequests k8_1096_0
    (endOf ledger))
end DFlat.Cartwheel

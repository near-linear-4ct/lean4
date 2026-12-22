import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_41

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1319_0 : manyTenRequests ledger ((pack8_1319.zip asks8_1319).drop 0) [
  0x9d410000008d0000399d412526,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x7500000085310000003931752526,
  0x0,
  0x0,
  0x9d00009d750039,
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

theorem verified8_1319 : Complete ledger (pack8_1319.zip asks8_1319) :=
    (severalTenRequests k8_1319_0
    (endOf ledger))
end DFlat.Cartwheel

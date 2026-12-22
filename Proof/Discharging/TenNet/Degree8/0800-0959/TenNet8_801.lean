import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_25

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_801_0 : manyTenRequests ledger ((pack8_801.zip asks8_801).drop 0) [
  0x0,
  0x0,
  0x35,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x39,
  0x0,
  0xa5993e410000a599413d,
  0x0,
  0x0,
  0x0,
  0x9941,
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
  0x3d,
  0x0] = true := by decide +kernel

theorem verified8_801 : Complete ledger (pack8_801.zip asks8_801) :=
    (severalTenRequests k8_801_0
    (endOf ledger))
end DFlat.Cartwheel

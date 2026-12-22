import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_23

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_758_0 : manyTenRequests ledger ((pack8_758.zip asks8_758).drop 0) [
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
  0x0,
  0x0,
  0x0,
  0x0,
  0x913d000091000000a635008d25913da59941,
  0x3500810039,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_758 : Complete ledger (pack8_758.zip asks8_758) :=
    (severalTenRequests k8_758_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_19

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_634_0 : manyTenRequests ledger ((pack8_634.zip asks8_634).drop 0) [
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
  0x3125413e00000031413d,
  0x0,
  0x0,
  0x0,
  0x3d,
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
  0x913d4125,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_634 : Complete ledger (pack8_634.zip asks8_634) :=
    (severalTenRequests k8_634_0
    (endOf ledger))
end DFlat.Cartwheel

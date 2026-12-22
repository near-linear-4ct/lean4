import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_31

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_996_0 : manyTenRequests ledger ((pack8_996.zip asks8_996).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x2d008d4100008500a59900002da5998541393e0000008da59941000000612d0000a59941000000a59941612d85393d,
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
  0x2d413e00002d3d,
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

theorem verified8_996 : Complete ledger (pack8_996.zip asks8_996) :=
    (severalTenRequests k8_996_0
    (endOf ledger))
end DFlat.Cartwheel

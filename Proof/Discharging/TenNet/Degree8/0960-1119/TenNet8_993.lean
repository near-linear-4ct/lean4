import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_31

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_993_0 : manyTenRequests ledger ((pack8_993.zip asks8_993).drop 0) [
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
  0x2d00000000612d00a5998d410000002d8500002da599000000612da5998541393e00008d00002d008da599410000a59941000000a59941612d0000a599410000a599410000a59941612d85393d,
  0x2d,
  0x0,
  0x0,
  0x2d,
  0x0] = true := by decide +kernel

theorem verified8_993 : Complete ledger (pack8_993.zip asks8_993) :=
    (severalTenRequests k8_993_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_21

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_687_0 : manyTenRequests ledger ((pack8_687.zip asks8_687).drop 0) [
  0x916941000000914100000091a52541692d,
  0x3d0000003d692d,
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
  0x3d41,
  0x0,
  0x692d00000000699aa59900a5990000a7259aa599692d3e41000069000069a599410000a599410000a64299000025002aa59941692d3d,
  0x0,
  0x0,
  0x0,
  0x3d00994100000099410000003d009941692d,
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
  0x41,
  0x0] = true := by decide +kernel

theorem verified8_687 : Complete ledger (pack8_687.zip asks8_687) :=
    (severalTenRequests k8_687_0
    (endOf ledger))
end DFlat.Cartwheel

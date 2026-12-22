import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_21

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_690_0 : manyTenRequests ledger ((pack8_690.zip asks8_690).drop 0) [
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
  0x0,
  0x2d0000a59900a59900a599692d3e410000a599410000a599410000a59941692d3d,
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
  0x0] = true := by decide +kernel

theorem verified8_690 : Complete ledger (pack8_690.zip asks8_690) :=
    (severalTenRequests k8_690_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_12

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_410_0 : manyTenRequests ledger ((pack8_410.zip asks8_410).drop 0) [
  0x91000000a52541913d,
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
  0xa55125,
  0x41,
  0x0,
  0xa699422500a59900a8a5999a25413e00a72500a929a725a599413d,
  0x0,
  0x0,
  0x0,
  0x91000000a52541913d,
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
  0xaa250000ac2629aa25410000b08d3a0000a8998d3d00ac26ad9aa799ab3d41aa250000a551b08d3aaa250000a8998da551aa253d0000b08d3aac26ad9aa799aa25ab3d41293e0000ae8ea68d3e00000000a92d2a5199a68d3d00ac2600a799ae8eab3da68dac263e41aa25af2939] = true := by decide +kernel

theorem verified8_410 : Complete ledger (pack8_410.zip asks8_410) :=
    (severalTenRequests k8_410_0
    (endOf ledger))
end DFlat.Cartwheel

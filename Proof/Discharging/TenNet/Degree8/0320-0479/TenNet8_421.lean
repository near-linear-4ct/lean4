import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_13

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_421_0 : manyTenRequests ledger ((pack8_421.zip asks8_421).drop 0) [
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
  0xa59900a7a5999a25413e00a62500a625a599413d,
  0x0,
  0x0,
  0x0,
  0x913d,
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
  0xaa250000ac2629aa25410000b08d3a0000a8998d3d00ac26ad9aa799ab3d41aa250000a551b08d3aaa250000a8998da551aa253d0000b08d3aac26ad9aa799aa25ab3d41293e0000ae8ea68d3e0000a93599a68d3d00ac2600a799ae8eab3da68dac263e41aa25af2939,
  0xaa2a51260000000000a9358d3a2641a6512900ab4100000000003d993500ae3eac3d8d3aab4129a5512500000000aa2a5100a851412635a78d00000000003e9d9935af41a78da6512900ac3dab41000000ad3e999dac3dab4129a78da5512539,
  0xa551250000a65129000000a78d3529a5512539] = true := by decide +kernel

theorem verified8_421 : Complete ledger (pack8_421.zip asks8_421) :=
    (severalTenRequests k8_421_0
    (endOf ledger))
end DFlat.Cartwheel

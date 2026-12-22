import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_4

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_147_0 : manyTenRequests ledger ((pack8_147.zip asks8_147).drop 0) [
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
  0xa7993d410000a942a5412a2500a83da62529,
  0x29,
  0x0,
  0x0,
  0xa525413e0000a525413d0000a6253ea73d29,
  0x0,
  0x0,
  0x0,
  0x3d422a2500a6252900a52500a5252941,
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
  0x4126ab3d3a00ac3da541000099ae42a541ac3d2a2500af3ead41a83d00ae42a735a83da54100ae42af3ea541a83d2a2539000000000041999dab3d3aa926000041af3ea735aa5da926a83d39a62529] = true := by decide +kernel

theorem verified8_147 : Complete ledger (pack8_147.zip asks8_147) :=
    (severalTenRequests k8_147_0
    (endOf ledger))
end DFlat.Cartwheel

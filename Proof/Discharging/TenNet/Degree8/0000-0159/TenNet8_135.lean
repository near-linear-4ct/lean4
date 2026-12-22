import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_4

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_135_0 : manyTenRequests ledger ((pack8_135.zip asks8_135).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa7993d4100a54100a93daa42a5412a25000041a83da62529,
  0xa52529,
  0x0,
  0x0,
  0xa8992a422500a525413e0000aa2a2500a799a525413d00000041a6253ea93d29,
  0x0,
  0x0,
  0x0,
  0x913d422a2500a6252900a52500a5252941,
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
  0xa9412600000000999da94126ac3d3a00b142ae3da5410000b33e99b142a541ae3d2a2500009db23eaf41a83d00b23eb142a735a83da54100ad5db142b23ea541a83d2a253900ab5d0000b04100003eb041999dac3d3aaa2600af41b23ea735ab5daa26a83d39a62529,
  0xa5413d2a2500a83d00a54100a735a83d2a25390000a83d39a62529,
  0xa635a73d2a25390000a82639a52529,
  0xab8d3a3ea93d000000ac9942af8ea93da78d3e390000a626390000ab8d3aae9aa899a93d00a899af8ea93da78da626393e4100000000ab8d3aac993e42a93d0000a78d3ea93dad4239a541b02a25aa29,
  0xa7412600000000003e999d2a00a72641aa8d3900a5410000af429daa8da5413900ab5d00b0420000ac3d3eb0428d3aa54100ab5dad3db042a541aa8d392a25000000a95d8d3aa82600000000003e9d99ae4135a95daa8da82639a62529,
  0xa68d2a253900a52529,
  0xa52529] = true := by decide +kernel

theorem verified8_135 : Complete ledger (pack8_135.zip asks8_135) :=
    (severalTenRequests k8_135_0
    (endOf ledger))
end DFlat.Cartwheel

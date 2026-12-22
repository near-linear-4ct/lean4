import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_4

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_152_0 : manyTenRequests ledger ((pack8_152.zip asks8_152).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xae422a25000085a525410000a899410000a89942a541ad2a253d0000a8993d00a99900a726a8993d410000aa9942a54100ad3dae42a5412a25af8539000085a625ab41ac3d00b03eab41ac3da625af853929,
  0xa89d42a541003d3a852a25000000a75da5412a25000000a942a54100a75da5413e2a25853900008500000041003e8539a62529,
  0x392a25000039a52529,
  0x29,
  0x85008d2a42250000008d3ea525410000000000a8992a422500a799a525413e000000ab422500a799a525413e85390000aa2a2500a799a525410000aa2a2500a799a52541ac85393d00a6250000008d3ea5254100000000a7999a41a6253e0000008e000000a7998e9a41a6253e8539a93d29,
  0x85392a25000039a52529,
  0x0,
  0x0,
  0x91422a2500a6252900a52500a5252941,
  0x3d2a2500a52529,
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
  0xa7993d4100a54100a93daa42a5412a25000041a83da62529,
  0xa52529,
  0x0] = true := by decide +kernel

theorem verified8_152 : Complete ledger (pack8_152.zip asks8_152) :=
    (severalTenRequests k8_152_0
    (endOf ledger))
end DFlat.Cartwheel

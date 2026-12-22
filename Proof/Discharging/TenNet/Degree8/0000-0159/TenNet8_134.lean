import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_4

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_134_0 : manyTenRequests ledger ((pack8_134.zip asks8_134).drop 0) [
  0xa52529,
  0xa9998500af3e8d2a42250000a899008d3ea525410000000000af8da9992a422500a899a525413e0000410000ad422500b19aa899a525413e8539000000008d42ab2a2500008da899a525410000ab2a2500a726a899a52541b085393d00008da62500000000859a008d3ea525410000ae9900aca8999a41a6253e0000410000ae998e0000a899aca8998e9a41a6253e8539aa3d29,
  0x390000390000850000a75da54185392a250000008539a62529,
  0x29,
  0x0,
  0x3d00003d91422a2500a6252900a52500a5252941,
  0x9d003d2a2500003da52529,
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
  0xa9993d00aa9900a726a9993d410000ab9942a54100ae3daf42a5412a2500a826ac41ad3da62529,
  0xa75da5412a2500a62529,
  0x29,
  0x0,
  0xa8992a422500a799a525413e0000aa2a2500a799a525413d00000000a7999a41a6253ea93d29,
  0x29,
  0x0,
  0x0,
  0x913d422a2500a6252900a52500a5252941,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_134 : Complete ledger (pack8_134.zip asks8_134) :=
    (severalTenRequests k8_134_0
    (endOf ledger))
end DFlat.Cartwheel

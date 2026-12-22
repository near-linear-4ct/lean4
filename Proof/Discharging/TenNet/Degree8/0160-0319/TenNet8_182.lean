import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_5

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_182_0 : manyTenRequests ledger ((pack8_182.zip asks8_182).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xac994226000000a8292639a9993d00aa99a726000000b2b12d2e6100af2dae5d2939a726a9993d4100a62900ab99a62900ad39a629ab993e42000000b02a5d39000000b12d612e00002db02a5d42a629a9993da54125,
  0xa729260000000000692e00a969a8612d2a5da541a62925,
  0x25,
  0x0,
  0xa629aa9942250000a726a8999aa525413e0000a9429900a62900a629a999422500a726a899a525413d,
  0xa52925,
  0x0,
  0x0,
  0x913d422500003da52541,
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
  0xa8993d00a72600a726a8993d41000000a629a9993e42000000aa2a5d42a629a8993da54125,
  0xa541a62925,
  0x0,
  0x0,
  0xa99942250000a7999aa525413e000000a899422500a626a799a525413d,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_182 : Complete ledger (pack8_182.zip asks8_182) :=
    (severalTenRequests k8_182_0
    (endOf ledger))
end DFlat.Cartwheel

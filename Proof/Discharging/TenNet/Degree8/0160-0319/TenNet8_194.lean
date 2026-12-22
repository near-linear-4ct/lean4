import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_6

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_194_0 : manyTenRequests ledger ((pack8_194.zip asks8_194).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa829260000a82926a9993d00aa99a72600000000002d5d2a00ad5d2939a726a9993d4100a6290000af5d2aa62900ac39a629ab993e420000002dae5d2aa629a9993da54125,
  0xa72926000000002d5d2aa541a62925,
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
  0xa8993d00a72600a726a8993d41000000a629a9993e420000aa5d2aa629a8993da54125,
  0xa541a62925,
  0x0,
  0x0,
  0xa99942250000a7999aa525413e000000a899422500a626a799a525413d,
  0x0] = true := by decide +kernel

theorem verified8_194 : Complete ledger (pack8_194.zip asks8_194) :=
    (severalTenRequests k8_194_0
    (endOf ledger))
end DFlat.Cartwheel

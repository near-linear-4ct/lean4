import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_10

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_333_0 : manyTenRequests ledger ((pack8_333.zip asks8_333).drop 0) [
  0x41000000006d422500000000a99942256d310000006d9a000000a7999a6d31a525413e00006d00000000a89942256d310000a7996da52500a799a52500a626a799a5256d31413d,
  0x6d3125,
  0x0,
  0x0,
  0x310000000000314225913d000000913da52541,
  0x3125,
  0x0,
  0x0,
  0x41,
  0x41,
  0x0,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0xa541256d0000a54125000000a6993d410000a6993da541256d31,
  0x6d3125,
  0x0,
  0x0,
  0x31000031a525413e00003100a5250000a5256d31413d,
  0x0,
  0x0,
  0x0,
  0x913d00003da52541,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_333 : Complete ledger (pack8_333.zip asks8_333) :=
    (severalTenRequests k8_333_0
    (endOf ledger))
end DFlat.Cartwheel

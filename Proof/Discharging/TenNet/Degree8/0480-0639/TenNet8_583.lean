import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_18

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_583_0 : manyTenRequests ledger ((pack8_583.zip asks8_583).drop 0) [
  0x0,
  0xa799422500a699000000a6996d9a0000a6999a0000a88da6999a6d3125413e000000006d312500a6990000a6996d250000a6992500a69900a551a699256d31413d,
  0x0,
  0x0,
  0x0,
  0x3141250000000000312541913d,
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
  0x0,
  0x6d3125413e000000006d31413d,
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
  0x0] = true := by decide +kernel

theorem verified8_583 : Complete ledger (pack8_583.zip asks8_583) :=
    (severalTenRequests k8_583_0
    (endOf ledger))
end DFlat.Cartwheel

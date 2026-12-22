import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_19

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_618_0 : manyTenRequests ledger ((pack8_618.zip asks8_618).drop 0) [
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
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa551413125,
  0x25,
  0x0,
  0xa5990000a5999a00a7a5999a3125413e0000a631250000a5992500a599a62531413d,
  0x0,
  0x0,
  0x0,
  0x9131412500000000a5312541913d,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_618 : Complete ledger (pack8_618.zip asks8_618) :=
    (severalTenRequests k8_618_0
    (endOf ledger))
end DFlat.Cartwheel

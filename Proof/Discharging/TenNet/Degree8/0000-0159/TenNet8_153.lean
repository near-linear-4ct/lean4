import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_4

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_153_0 : manyTenRequests ledger ((pack8_153.zip asks8_153).drop 0) [
  0x0,
  0xa8992a422500a525413e0000aa2a2500a799a525413d00000041a6253ea93d29,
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
  0x0] = true := by decide +kernel

theorem verified8_153 : Complete ledger (pack8_153.zip asks8_153) :=
    (severalTenRequests k8_153_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_4

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_131_0 : manyTenRequests ledger ((pack8_131.zip asks8_131).drop 0) [
  0x29,
  0x0,
  0xa7993d00352a422500a6252900a52500a5252941000041000041299100000000009900a8913d422a2500003da62529000099a52500003da525294139,
  0x850000850000004100009100413d852a258d00009d000026410091a525290000a5252939,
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
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_131 : Complete ledger (pack8_131.zip asks8_131) :=
    (severalTenRequests k8_131_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_12

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_407_0 : manyTenRequests ledger ((pack8_407.zip asks8_407).drop 0) [
  0xa8994225000000a6519a29a79900a551aaa7999a25413e00a92500ab29a925a799413d,
  0x0,
  0x0,
  0x0,
  0x91000000a52541913d,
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
  0xa55125,
  0x41,
  0x0,
  0xa699422500a59900a8a5999a25413e00a72500a929a725a599413d,
  0x0,
  0x0,
  0x0,
  0x91000000a52541913d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_407 : Complete ledger (pack8_407.zip asks8_407) :=
    (severalTenRequests k8_407_0
    (endOf ledger))
end DFlat.Cartwheel

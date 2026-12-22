import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_17

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_562_0 : manyTenRequests ledger ((pack8_562.zip asks8_562).drop 0) [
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
  0xa78da6999a25413e0000a69900a551a69925413d,
  0x0,
  0x0,
  0x0,
  0x3d,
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
  0xa5999a25413e000000a59925413d,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_562 : Complete ledger (pack8_562.zip asks8_562) :=
    (severalTenRequests k8_562_0
    (endOf ledger))
end DFlat.Cartwheel

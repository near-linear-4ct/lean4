import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_20

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_656_0 : manyTenRequests ledger ((pack8_656.zip asks8_656).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa78da6999a25413e0000a69900a551a69925413d,
  0x0,
  0x0,
  0x0,
  0x3d00003d914125,
  0x39,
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
  0x0] = true := by decide +kernel

theorem verified8_656 : Complete ledger (pack8_656.zip asks8_656) :=
    (severalTenRequests k8_656_0
    (endOf ledger))
end DFlat.Cartwheel

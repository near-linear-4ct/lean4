import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_22

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_712_0 : manyTenRequests ledger ((pack8_712.zip asks8_712).drop 0) [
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
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa5992541,
  0x3d00009d000000919d3d41,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_712 : Complete ledger (pack8_712.zip asks8_712) :=
    (severalTenRequests k8_712_0
    (endOf ledger))
end DFlat.Cartwheel

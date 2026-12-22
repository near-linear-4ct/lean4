import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_42

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1362_0 : manyTenRequests ledger ((pack8_1362.zip asks8_1362).drop 0) [
  0x0,
  0x41,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x31,
  0x0,
  0x3d000069003581,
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
  0x0] = true := by decide +kernel

theorem verified8_1362 : Complete ledger (pack8_1362.zip asks8_1362) :=
    (severalTenRequests k8_1362_0
    (endOf ledger))
end DFlat.Cartwheel

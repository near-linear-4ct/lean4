import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_0

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_0_0 : manyTenRequests ledger ((pack8_0.zip asks8_0).drop 0) [
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5] = true := by decide +kernel

theorem verified8_0 : Complete ledger (pack8_0.zip asks8_0) :=
    (severalTenRequests k8_0_0
    (endOf ledger))
end DFlat.Cartwheel

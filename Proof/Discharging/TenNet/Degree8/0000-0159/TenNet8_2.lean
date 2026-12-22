import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_0

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_2_0 : manyTenRequests ledger ((pack8_2.zip asks8_2).drop 0) [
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

theorem verified8_2 : Complete ledger (pack8_2.zip asks8_2) :=
    (severalTenRequests k8_2_0
    (endOf ledger))
end DFlat.Cartwheel

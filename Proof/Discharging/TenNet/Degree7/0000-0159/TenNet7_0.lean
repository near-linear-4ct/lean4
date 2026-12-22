import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_0

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_0_0 : manyTenRequests ledger ((pack7_0.zip asks7_0).drop 0) [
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

theorem verified7_0 : Complete ledger (pack7_0.zip asks7_0) :=
    (severalTenRequests k7_0_0
    (endOf ledger))
end DFlat.Cartwheel

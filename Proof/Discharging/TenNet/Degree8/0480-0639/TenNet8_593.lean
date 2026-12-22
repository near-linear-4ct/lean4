import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_18

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_593_0 : manyTenRequests ledger ((pack8_593.zip asks8_593).drop 0) [
  0x35,
  0x41,
  0x0,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0xa541253539,
  0x3d39,
  0x0,
  0xa78d39a6999a25413e0000a69900a551a69925413d,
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
  0x3d,
  0x0] = true := by decide +kernel

theorem verified8_593 : Complete ledger (pack8_593.zip asks8_593) :=
    (severalTenRequests k8_593_0
    (endOf ledger))
end DFlat.Cartwheel

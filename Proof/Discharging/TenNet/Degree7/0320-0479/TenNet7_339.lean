import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_10

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_339_0 : manyTenRequests ledger ((pack7_339.zip asks7_339).drop 0) [
  0x0,
  0x0,
  0x6d6500006500003500003565857d0000890000002d656d00007d0000656d00007d0000218900007100216d495541,
  0x6155,
  0x6155,
  0x55,
  0x55,
  0x55,
  0x55,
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
  0x0] = true := by decide +kernel

theorem verified7_339 : Complete ledger (pack7_339.zip asks7_339) :=
    (severalTenRequests k7_339_0
    (endOf ledger))
end DFlat.Cartwheel

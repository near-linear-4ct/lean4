import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_10

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_347_0 : manyTenRequests ledger ((pack8_347.zip asks8_347).drop 0) [
  0x0,
  0x0,
  0x81000081000000813d000000353d91422500003500003581a52541,
  0x3d2500810000000081352539,
  0x0,
  0x0,
  0x41,
  0x41,
  0x0,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0xa6993d410000a6993da54125,
  0x0,
  0x0,
  0x0,
  0xa525413e0000a525413d,
  0x0,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_347 : Complete ledger (pack8_347.zip asks8_347) :=
    (severalTenRequests k8_347_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_40

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1297_0 : manyTenRequests ledger ((pack8_1297.zip asks8_1297).drop 0) [
  0x41,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0x753126,
  0x0,
  0x0,
  0x3126,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0x3126,
  0x0,
  0x0,
  0x3126,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0xa5295139253a26,
  0x0] = true := by decide +kernel

theorem verified8_1297 : Complete ledger (pack8_1297.zip asks8_1297) :=
    (severalTenRequests k8_1297_0
    (endOf ledger))
end DFlat.Cartwheel

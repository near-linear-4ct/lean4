import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_40

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1287_0 : manyTenRequests ledger ((pack8_1287.zip asks8_1287).drop 0) [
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
  0x0,
  0x0,
  0xa551292500000000a845512629000000a745512a000000a68d3d52a5512925393a,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1287 : Complete ledger (pack8_1287.zip asks8_1287) :=
    (severalTenRequests k8_1287_0
    (endOf ledger))
end DFlat.Cartwheel

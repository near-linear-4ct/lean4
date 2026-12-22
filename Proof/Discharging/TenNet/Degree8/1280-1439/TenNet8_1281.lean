import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_40

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1281_0 : manyTenRequests ledger ((pack8_1281.zip asks8_1281).drop 0) [
  0x41,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0x692d,
  0x0,
  0x0,
  0x2d,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0x2d,
  0x0,
  0x0,
  0x2d,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0x6939513a26005d290000000069005d393a000000000000ac452e6939523aa55100af52a5515d292500000000a551252900000000aa5da845512a25000000a945a65d512600000000418d0000ae818ea78d3d52a5512529393a0000000000005e512a25000000005e51260000000000ab818d8e3d52a5512529000000005e00a84500aa5da8455e512a250000005e00a945ada65d5e51260000a73d8d00000000999d410000009d418d00004500b0994100004500009941ae818ea78d3d52a5512529393a692d,
  0xa551005d29250000000000a5512529393a0000000000a5512529393a692d] = true := by decide +kernel

theorem verified8_1281 : Complete ledger (pack8_1281.zip asks8_1281) :=
    (severalTenRequests k8_1281_0
    (endOf ledger))
end DFlat.Cartwheel

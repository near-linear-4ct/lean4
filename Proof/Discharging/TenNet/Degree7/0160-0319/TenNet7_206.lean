import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_6

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_206_0 : manyTenRequests ledger ((pack7_206.zip asks7_206).drop 0) [
  0x0,
  0x313500000079357d00000000007e7932000000a77e7921a58531350000008536000000a8492521a58500a621a58579357d39,
  0x390089000000a589398535,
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
  0xa921853a000000ab31792100ac79000000ae4925ad7a31ac792186a68539360000a5317900a779a83a850000a531790000ae492521aa86a6853935,
  0x514d4925,
  0x0,
  0x0,
  0x7e793200a58531393500000000853936000079000000a7492521a58500a621a5857939357d,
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
  0xa721853a00000000aa4925a9792186a58539360000a63a85000000aa492521a886a5853935] = true := by decide +kernel

theorem verified7_206 : Complete ledger (pack7_206.zip asks7_206) :=
    (severalTenRequests k7_206_0
    (endOf ledger))
end DFlat.Cartwheel

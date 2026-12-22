import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_8

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_260_0 : manyTenRequests ledger ((pack7_260.zip asks7_260).drop 0) [
  0x0,
  0x0,
  0x7d35000000313500000031357d2d00007d000000317d350000000085367d00007d00000000853a00717d31352d6d00008500003100000085317d35000000a77932000000a5857e7931350000a585360000a77932a58500008531357d2d00007da58500000000007e79322e0000a5852e3100a92e00a92e797d35000000a879367da585a6352d6d39,
  0x8900000000a58939852d3500002d6d000000896d000089000039000039896d2d31,
  0x0,
  0x0,
  0x6d39000000a585396d2d,
  0x39000000396d2d,
  0x0,
  0x0,
  0x6d2d,
  0x39000000396d2d,
  0x0,
  0x0,
  0xa879853a000000aa7a31a97986a58539360000a63a8500000000ab316d7571a786a5853935,
  0x0,
  0x0,
  0x0,
  0x7d3500008500003100008500a585797d3539,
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
  0xa58539360000a5853935,
  0x0] = true := by decide +kernel

theorem verified7_260 : Complete ledger (pack7_260.zip asks7_260) :=
    (severalTenRequests k7_260_0
    (endOf ledger))
end DFlat.Cartwheel

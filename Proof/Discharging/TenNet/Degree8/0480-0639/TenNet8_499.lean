import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_15

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_499_0 : manyTenRequests ledger ((pack8_499.zip asks8_499).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa651412600000000a862295d2d0000002a5d0000a75d2a00a75d292d61a551000000aa292d5d00000000292a5da92d61a5514125,
  0xa5513d4125,
  0x0,
  0xa8994225000000a951269aa6990000ab398da551000000000029615dae2dad8e39ac8da551a6999a25413e0000a55100a551a79942250000aa9aa95126a699000000002a0029615dae2daa9aa551a69925413d,
  0xa5514125,
  0x0,
  0x0,
  0x3d009941000000913d000000a55100993e9100a699a5510000000029615da72da551a699913d4125,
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
  0xa551000000a7292d5d0000002a5da62d61a5514125,
  0x4125,
  0x0,
  0xa899422500a69900a5510000000029615dac2dab8da551a6999a25413e000000a79942250000a95126a6990000000029615dac2daa9aa551a69925413d,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_499 : Complete ledger (pack8_499.zip asks8_499) :=
    (severalTenRequests k8_499_0
    (endOf ledger))
end DFlat.Cartwheel

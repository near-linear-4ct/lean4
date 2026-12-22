import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_15

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_502_0 : manyTenRequests ledger ((pack8_502.zip asks8_502).drop 0) [
  0x0,
  0xa551000000a7292d5d0000002a5da62d61a5514125,
  0x4125,
  0x0,
  0xa899422500a69900a5510000ac8e39ab8da551a6999a25413e000000a79942250000a95126a6990000000029615dad2daa9aa551a69925413d,
  0x0,
  0x0,
  0x0,
  0x994100003d0000910000a5510099913d4125,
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
  0xa5514125,
  0x25,
  0x0,
  0xa6990000a98da551a6999a25413e000000a799422500a69900a89aa551a69925413d,
  0x0,
  0x0,
  0x0,
  0x994100003d0000910000a5510099913d4125,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_502 : Complete ledger (pack8_502.zip asks8_502) :=
    (severalTenRequests k8_502_0
    (endOf ledger))
end DFlat.Cartwheel

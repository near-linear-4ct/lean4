import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_6

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_214_0 : manyTenRequests ledger ((pack7_214.zip asks7_214).drop 0) [
  0x2d,
  0x2d002939,
  0x8900008939,
  0x0,
  0x0,
  0x2939,
  0x8900008939,
  0x0,
  0x0,
  0x0,
  0xa8792186a58539360000a63a8500a786a5853935,
  0x0,
  0x0,
  0x0,
  0x35000000007939357d,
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
  0xa58539360000a5853935,
  0x0,
  0x0,
  0x0,
  0x35000000007939357d] = true := by decide +kernel

theorem verified7_214 : Complete ledger (pack7_214.zip asks7_214) :=
    (severalTenRequests k7_214_0
    (endOf ledger))
end DFlat.Cartwheel

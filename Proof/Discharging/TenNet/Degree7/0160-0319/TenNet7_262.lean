import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_8

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_262_0 : manyTenRequests ledger ((pack7_262.zip asks7_262).drop 0) [
  0x3100003171,
  0x0,
  0x0,
  0x7e793235007d0000350000357d31,
  0x3571790031,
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
  0x357d,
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
  0xa58539360000a5853935] = true := by decide +kernel

theorem verified7_262 : Complete ledger (pack7_262.zip asks7_262) :=
    (severalTenRequests k7_262_0
    (endOf ledger))
end DFlat.Cartwheel

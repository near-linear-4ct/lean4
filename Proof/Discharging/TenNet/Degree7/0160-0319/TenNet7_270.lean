import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_8

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_270_0 : manyTenRequests ledger ((pack7_270.zip asks7_270).drop 0) [
  0x0,
  0x2d,
  0x652d,
  0x0,
  0x0,
  0xa685390000000071310000002da979ae7131853a0000002d00007a713100007900ac7aab7900ac7aab792daf713186a68539360000790000a73a850000a73a852e0000a73a852dad7131000071007900a88600a8862e0000aa217aa579a8862dad7131a6853935,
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
  0x0] = true := by decide +kernel

theorem verified7_270 : Complete ledger (pack7_270.zip asks7_270) :=
    (severalTenRequests k7_270_0
    (endOf ledger))
end DFlat.Cartwheel

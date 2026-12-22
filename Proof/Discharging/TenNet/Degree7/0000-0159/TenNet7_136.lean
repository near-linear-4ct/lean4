import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_4

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_136_0 : manyTenRequests ledger ((pack7_136.zip asks7_136).drop 0) [
  0x390089003500003500890000007d85003500893921,
  0x0,
  0x0,
  0x0,
  0x39,
  0x0,
  0x0,
  0x0,
  0x39,
  0x0,
  0x0,
  0x89363185490000008536a935a64939220000003a0000350000a73585aa893a3631a54900a88900ab31a88936a735a5493921,
  0x35390000a5353921,
  0x0,
  0xa7853a210000ac2286a68500a549aa79aba6858621393600a82100a922a685a8213935,
  0xa5490000a78536a635a5493921,
  0x0,
  0x0,
  0xa87e7921393500000000a7793921360000a62239a521357d,
  0x3921,
  0x0,
  0x0,
  0x0,
  0x39,
  0x0,
  0x0,
  0x0,
  0x39,
  0x0,
  0x0,
  0xa649392200a5490000a88936a735a5493921,
  0x3921] = true := by decide +kernel

theorem verified7_136 : Complete ledger (pack7_136.zip asks7_136) :=
    (severalTenRequests k7_136_0
    (endOf ledger))
end DFlat.Cartwheel

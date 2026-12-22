import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_4

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_131_0 : manyTenRequests ledger ((pack7_131.zip asks7_131).drop 0) [
  0x0,
  0x0,
  0x7d35000085000031a87d3522390000007d350000850000aa7e79a77d353a00a54900850000a979a685367d00a549a68500a549a685ab7e79a77d353921,
  0x893921,
  0x0,
  0x0,
  0xa685a5493921,
  0x8939,
  0x0,
  0x0,
  0x0,
  0x8939,
  0x0,
  0x0,
  0xa649392200a5490000a88936a735a5493921,
  0x3921,
  0x0,
  0xa6853a2100a58500a979aaa5858621393600a72100a822a585a7213935,
  0xa5493921,
  0x0,
  0x0,
  0x8500a77d3522390000008500a67d353a000000a879a585367d0000a97e79a67d353921,
  0x3921,
  0x0,
  0x0,
  0x0,
  0x39,
  0x0,
  0x0,
  0x0,
  0x39,
  0x0] = true := by decide +kernel

theorem verified7_131 : Complete ledger (pack7_131.zip asks7_131) :=
    (severalTenRequests k7_131_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_8

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_266_0 : manyTenRequests ledger ((pack7_266.zip asks7_266).drop 0) [
  0x0,
  0xa585390000000071310000a879ac7131853a000000007a713100007900aa7aa979ad713186a58539360000790000710079a585390000a63a850000a63a852e0000a63a852d00a78600a7862e00a7862da58539ab713135,
  0x7131,
  0x0,
  0x0,
  0x350000357d39,
  0x35,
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
  0x0] = true := by decide +kernel

theorem verified7_266 : Complete ledger (pack7_266.zip asks7_266) :=
    (severalTenRequests k7_266_0
    (endOf ledger))
end DFlat.Cartwheel

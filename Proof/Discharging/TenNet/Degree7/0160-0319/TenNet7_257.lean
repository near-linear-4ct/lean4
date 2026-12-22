import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_8

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_257_0 : manyTenRequests ledger ((pack7_257.zip asks7_257).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xb2367932000000af853aad793631000000a73a85ab793200a985ac7aa579313500000000b2793286a685360000b07aae6dab7932a6853500a685a86d00a86db186a685ad7936aa353139,
  0xa76d357932000000a86d7a3500a66da5357931,
  0x0,
  0x0,
  0xa58539,
  0x7931,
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
  0x0] = true := by decide +kernel

theorem verified7_257 : Complete ledger (pack7_257.zip asks7_257) :=
    (severalTenRequests k7_257_0
    (endOf ledger))
end DFlat.Cartwheel

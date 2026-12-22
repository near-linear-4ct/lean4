import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_8

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_265_0 : manyTenRequests ledger ((pack7_265.zip asks7_265).drop 0) [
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
  0x0] = true := by decide +kernel

theorem verified7_265 : Complete ledger (pack7_265.zip asks7_265) :=
    (severalTenRequests k7_265_0
    (endOf ledger))
end DFlat.Cartwheel

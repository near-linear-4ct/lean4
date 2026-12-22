import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_7

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_227_0 : manyTenRequests ledger ((pack7_227.zip asks7_227).drop 0) [
  0x0,
  0x0,
  0x0,
  0xa58539360000a5853935,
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
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xb73679320000b1213a0000b121b3853ab0793631000000a73a85ae793200ab6dac85af7aa5793135000000b66d21320000b77932000000b66d21b7793286a685360000a8862100b26d00a886b47ab26d21ae7932a6853500aa6da92100a921b586a685b07936ad353139,
  0xaa6d7a3500a86d00ad85ae39a86d3579320000a52d6d00000085ac396d000085ac39a96d7a350000000036893a00ab8939a76da6357931,
  0x31,
  0x0,
  0x3135000000357da63179a5852139,
  0x790000000039897931,
  0x0] = true := by decide +kernel

theorem verified7_227 : Complete ledger (pack7_227.zip asks7_227) :=
    (severalTenRequests k7_227_0
    (endOf ledger))
end DFlat.Cartwheel

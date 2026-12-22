import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_7

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_255_0 : manyTenRequests ledger ((pack7_255.zip asks7_255).drop 0) [
  0x0,
  0x0,
  0x0,
  0xb93679320000b2853a0000b786b2853ab0793631000000a73a85ae793200ab6dac85af7aa5793135000000b32d6d320000b979320000b86db9793286a6853600a88600a886b47ab16dae7932a6853500a921a685aa6d00b57aaa6db686a685b07936ad353139,
  0xab6d7a3500a86d0000ac6e2da86d3579320000a52d6d0000a52d6d000085ad39a96d7a350000aa6e2da76da6357931,
  0x31,
  0x0,
  0x3135000000357da6317921a58539,
  0x790000000039897931,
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
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified7_255 : Complete ledger (pack7_255.zip asks7_255) :=
    (severalTenRequests k7_255_0
    (endOf ledger))
end DFlat.Cartwheel

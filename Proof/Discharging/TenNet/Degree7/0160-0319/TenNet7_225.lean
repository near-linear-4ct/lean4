import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_7

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_225_0 : manyTenRequests ledger ((pack7_225.zip asks7_225).drop 0) [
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
  0x39,
  0x0,
  0x0,
  0x0,
  0xa82136853a00be3679320000b4213a00b78500b421b6853ab37936310000a73a8500b56d00b56da73a85b179320000b96e2dae6daf85b27aa5793135000000b879bd6d21320000be79320000ab7921000000bc6e2dbd6d21be793286a685360000aa79a9862100ba7ab56d0000bc6e2da986ba7ab56d21b17932a6853500a685ad6dac2100ad6dac21bb86a685b37936b0353139,
  0x36b339892d6d0000000085b3392d6d0000ad6e2dab6d7a350000ac6e2da86d0000b085b239ac6e2da86d35793200000036ae398900a52d6d000085af3900a52d6d00b185af39a96d7a35000000000036893a00ae8939aa6e2da76da6357931,
  0xa5793531,
  0x0,
  0xa685213a00a5850000a83135000000aa3236a7357da93179a5852139,
  0x3989006d7d32790000003989000039000035a539897931,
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

theorem verified7_225 : Complete ledger (pack7_225.zip asks7_225) :=
    (severalTenRequests k7_225_0
    (endOf ledger))
end DFlat.Cartwheel

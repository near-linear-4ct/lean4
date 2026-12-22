import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_7

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_239_0 : manyTenRequests ledger ((pack7_239.zip asks7_239).drop 0) [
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
  0x39,
  0x0,
  0x0,
  0xb56d36853a00b83679320000a73a8500b16d00b16da73a85ae7932350000b2853a0000b686b2853ab0793600ab6dac85af7aa5793531000000a9796d320000b879320000b76db8793286a6853600a88600a886b37ab16dae7932a6853500a685aa6d00aa6db486a685b07936ad353139,
  0x36b039896d0000000085af392d6d000085b239aa6d7a350000000036893a00b18939a86d0000b3893aad85ae39a86d3579320000a52d6d00000085ac396d000085ac39a96d7a350000000036893a00ab8939a76da6357931,
  0x31,
  0x0,
  0xa621853a000000003135000000357da7317921a58539,
  0x3989006d7d32790000003989000039000035a539897931,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified7_239 : Complete ledger (pack7_239.zip asks7_239) :=
    (severalTenRequests k7_239_0
    (endOf ledger))
end DFlat.Cartwheel

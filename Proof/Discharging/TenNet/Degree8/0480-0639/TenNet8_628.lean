import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_19

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_628_0 : manyTenRequests ledger ((pack8_628.zip asks8_628).drop 0) [
  0x0,
  0x0,
  0x328135,
  0x250000000032813541,
  0x0,
  0x0,
  0xa55132a841253539000000a55141250000a669a741390000a551410000008985a669a551a74139253531,
  0x31000000003d41000000a53d3141253539,
  0x31,
  0xaa994225000000000000ad8d3539269a31a799000000ae8ead8d39a7999a000000a551ac8d3539b0a7999a3125413e000000a89942af312500a799000000a969a5513532a7992500000000ab51a68d353926a799af2531413d,
  0xa55135413125,
  0x0,
  0x0,
  0xa5510099353e913141250000000000003935312541000000000000a5510099008d39a66935312541913d,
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
  0xa551413125,
  0x25,
  0x0,
  0xa5990000a5999a00a7a5999a3125413e0000a631250000a5992500a599a62531413d,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_628 : Complete ledger (pack8_628.zip asks8_628) :=
    (severalTenRequests k8_628_0
    (endOf ledger))
end DFlat.Cartwheel

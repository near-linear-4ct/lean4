import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_7

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_241_0 : manyTenRequests ledger ((pack8_241.zip asks8_241).drop 0) [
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
  0xa82d293d00002d00a79900a8292d3d410000a6294200a629a7993da54125,
  0xa52925,
  0x0,
  0x0,
  0x2d9a3e41000000a62629a799413d00003da54125,
  0x0,
  0x0,
  0x0,
  0x3d422500003da52541,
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
  0xb269b19932364226000000a839b199422600a839af6900a839af69aa262900a839af69bc99b426423235000000a629b269323600a839a629000000b795913d000000b795913d000000b795913d000000b795913db665615d2da839af69a629323500a629b09900a629b099ad363900a629b099bb69b5363200000000b795918d3d00000000b795918d3d00000000b795918d3db665612da629b099a839b332354225000000ab69b1994226ac3600a629ab69ac36b94225a73531000000ae99b2693236a92600a839ae99a926ba3235a525b83141] = true := by decide +kernel

theorem verified8_241 : Complete ledger (pack8_241.zip asks8_241) :=
    (severalTenRequests k8_241_0
    (endOf ledger))
end DFlat.Cartwheel

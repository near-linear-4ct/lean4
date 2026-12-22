import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_7

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_238_0 : manyTenRequests ledger ((pack8_238.zip asks8_238).drop 0) [
  0x0,
  0x0,
  0x41,
  0x41,
  0x0,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0x2d290000a899a92d293d0000aa292d00a726a89900a899a9292d3d410000a6294200a629a8993da54125,
  0x2d2900a52925,
  0x25,
  0x0,
  0xa726292d9a3e410000002d290000a72629a899413d000000a9993e4200a6293da54125,
  0x25,
  0x0,
  0x0,
  0x3d00000000913d4225000000913da52541,
  0x25,
  0x0,
  0x0,
  0x41,
  0x41,
  0x0,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0xa6262d293900a52900a5293925,
  0xac8d3a3eab3d000000ad9942b08eab3da98d3e390000a726390000ac8d3a00aa99afaa99ac8d3a9aab3d00aa99a726b08eab3da98d393e4100003d0000b08eab3da98d3e3900000000ad9942ac8d3a3eab3d00a8260000ad9942b08eab3da98d3e3929000000aa99a72629390000a72629afaa99afaa99ac8d3a9aab3d00aa99b08eab3da98d00af9aaa99b08eab3da98da72629393e412d00a62900a62900a629ad9900a629ad99ac8d3a3e42ab3d00a629ae4200a629b08eab3dae42a98d3e39a54125] = true := by decide +kernel

theorem verified8_238 : Complete ledger (pack8_238.zip asks8_238) :=
    (severalTenRequests k8_238_0
    (endOf ledger))
end DFlat.Cartwheel

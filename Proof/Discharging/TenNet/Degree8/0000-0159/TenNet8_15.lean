import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_0

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_15_0 : manyTenRequests ledger ((pack8_15.zip asks8_15).drop 0) [
  0x0,
  0xa5,
  0xae410000b23ead3d99ac2eae413100003d00b23ead3d99aa2aae41a7312d00003d00b23ead3d99ae41000000b1423e9dad3d00009db23ead3d99ae4131ab2ea62da82629000000993ead3db042ae41a92a0000af39b2993ead3db042ae41310000af39b2993ead3db042ae41a7312da52925,
  0xa9413d00a826a72d00a72da9413d290000a5413100a5412da62925,
  0xa62da52529,
  0xa7262900a529ac4225aa410000ae8d2d00ae8d00af99ae8d2d2500a92eae8da525a62d290000a82aae8d2d00ae8da62da72629ad99ac2542aa413eab3d,
  0xa8264100000000003d9d3e99aa2a00ac9dad3d412d000000ae3d993e00003daf429da5410000b0ae3d993e0000008d3e00ae993daf429da5412d2500000000003d9d3e9900ac9dad3d41ab2ea926a72da62529,
  0xa52529,
  0x0,
  0xa7262900a529a94225000000992d000099a7262900a529a9422591000000aa99422d00a62da7262900a529a94225ab913da841,
  0xa82641000000003d9d42aa2a00ac9d00ac9dae913d412d0000003dad9d42a54100003d000000913dad9d42a5412d25000000003d9d4200ac9d41ab2ea72da926a62529,
  0x0,
  0x0,
  0xa6262900a529a84225a741,
  0xa826429d2900a62900aa429d2500a99d00a7a525292641,
  0x0,
  0x0,
  0xa5262900a74225a641,
  0xa826429d2900a62900aa429d2500a99d00a7a525292641,
  0x0,
  0x0,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5] = true := by decide +kernel

theorem verified8_15 : Complete ledger (pack8_15.zip asks8_15) :=
    (severalTenRequests k8_15_0
    (endOf ledger))
end DFlat.Cartwheel

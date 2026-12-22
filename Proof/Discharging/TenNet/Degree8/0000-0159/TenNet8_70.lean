import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_2

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_70_0 : manyTenRequests ledger ((pack8_70.zip asks8_70).drop 0) [
  0x8500000035390000a62639852900000035390000a72a3985a52925,
  0xa52529,
  0x0,
  0xa7262900a6290000a8993d0035a62942250000003529a5254100003d00a525419100000000a629914225000000a6294225a9913d000000913da5254139,
  0xa52925000000009d00004100913d29850000009d00004100913d85a529258d0000a5292539,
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
  0xa83da74100a942a741a83d2500a626a741a83da52529,
  0xa6262900a72aa52925,
  0x25,
  0x0,
  0xa99900a629a999254200aaa7999aa525413ea83d,
  0xa52925,
  0x0,
  0x0,
  0x91422500a6913d00003da52541,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_70 : Complete ledger (pack8_70.zip asks8_70) :=
    (severalTenRequests k8_70_0
    (endOf ledger))
end DFlat.Cartwheel

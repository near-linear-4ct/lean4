import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_1

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_52_0 : manyTenRequests ledger ((pack8_52.zip asks8_52).drop 0) [
  0x0,
  0x0,
  0x992900a62900a629000099a629914225000000a799a6294225a8913d00009100a8913da52541,
  0xa52925,
  0x0,
  0x0,
  0xa629422500a52541,
  0x250041,
  0x0,
  0x0,
  0x41,
  0x250041,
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
  0xa629914225000000a6294225a7913d000000913da52541,
  0xa52925,
  0x0,
  0x0,
  0x41,
  0x41,
  0x0,
  0x0,
  0x0,
  0x41] = true := by decide +kernel

theorem verified8_52 : Complete ledger (pack8_52.zip asks8_52) :=
    (severalTenRequests k8_52_0
    (endOf ledger))
end DFlat.Cartwheel

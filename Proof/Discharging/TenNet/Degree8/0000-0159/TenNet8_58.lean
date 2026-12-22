import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_1

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_58_0 : manyTenRequests ledger ((pack8_58.zip asks8_58).drop 0) [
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
  0x0,
  0x0,
  0x0,
  0x0,
  0xa83da74100a942a741a83d2500a626a741a83da52529,
  0xa52925,
  0x0,
  0x0,
  0xa629a99925420000a7999aa525413ea83d,
  0x0,
  0x0,
  0x0,
  0x91422500a6913d00003da52541,
  0x0] = true := by decide +kernel

theorem verified8_58 : Complete ledger (pack8_58.zip asks8_58) :=
    (severalTenRequests k8_58_0
    (endOf ledger))
end DFlat.Cartwheel

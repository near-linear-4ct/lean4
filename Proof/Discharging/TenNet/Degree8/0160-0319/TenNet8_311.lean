import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_9

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_311_0 : manyTenRequests ledger ((pack8_311.zip asks8_311).drop 0) [
  0x0,
  0x993e8d91a639422500a52541,
  0x3da64126000000a739429d000000999d0000a8429d913da54125,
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
  0xa5254100a79900a93a00a93aa799422500a626a799a525413da839,
  0xa83d3aa5412500a741a63d00a942a63da5412539,
  0xa5413925,
  0x0,
  0xa78d3a3d000000a92542a88d3ea63d39000000a88d393e0000a78d3aa6393da52541,
  0xa63d8d390000a5413a000000a7423d9d00009da63d8da5413925,
  0x0,
  0x0,
  0x41,
  0x398d25,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_311 : Complete ledger (pack8_311.zip asks8_311) :=
    (severalTenRequests k8_311_0
    (endOf ledger))
end DFlat.Cartwheel

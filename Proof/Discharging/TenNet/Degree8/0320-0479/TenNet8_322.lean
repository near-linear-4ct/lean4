import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_10

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_322_0 : manyTenRequests ledger ((pack8_322.zip asks8_322).drop 0) [
  0x0,
  0x31000031a525413e00003100a5250000a5257531413d,
  0x0,
  0x0,
  0x0,
  0x913d00003da52541,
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
  0xab990000ab99aa8d3a25423ea93d00000000a899aa8d3a9a3ea93da525410000ad8ea93da78d3e00ac4200ad8ea93dac42a78d3e250000a626ad8ea93da78d3ea5254139,
  0xa84135a68d39000000a7358d3aa541000000a9429d35a68da5413925,
  0x0,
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
  0x0] = true := by decide +kernel

theorem verified8_322 : Complete ledger (pack8_322.zip asks8_322) :=
    (severalTenRequests k8_322_0
    (endOf ledger))
end DFlat.Cartwheel

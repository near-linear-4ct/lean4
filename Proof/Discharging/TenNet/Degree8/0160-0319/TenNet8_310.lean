import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_9

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_310_0 : manyTenRequests ledger ((pack8_310.zip asks8_310).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa6993d410000a6993da54125,
  0x0,
  0x0,
  0x0,
  0xa525413e0000a525413d,
  0x0,
  0x0,
  0x0,
  0xa52541,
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
  0xa62641a78d39000000a9428d3aa5410000a8429da78da5413925,
  0x0] = true := by decide +kernel

theorem verified8_310 : Complete ledger (pack8_310.zip asks8_310) :=
    (severalTenRequests k8_310_0
    (endOf ledger))
end DFlat.Cartwheel

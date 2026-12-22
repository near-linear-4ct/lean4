import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_8

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_280_0 : manyTenRequests ledger ((pack8_280.zip asks8_280).drop 0) [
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
  0x0,
  0x0,
  0x0,
  0x0,
  0xa88d3a25423ea73d00000000a88d3a9a3ea73da525410000aa8ea73da68d3e0000a73da942a68d3e250000aa8ea73da68d3ea5254139,
  0xa68d3900a541000000a7429d35a68da5413925,
  0x0,
  0x0,
  0xa52541,
  0xa6412600009d00009d00009d913da54125,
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
  0x41000000a83aa699422500a699a525413da739] = true := by decide +kernel

theorem verified8_280 : Complete ledger (pack8_280.zip asks8_280) :=
    (severalTenRequests k8_280_0
    (endOf ledger))
end DFlat.Cartwheel

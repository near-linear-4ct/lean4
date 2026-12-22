import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_7

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_253_0 : manyTenRequests ledger ((pack8_253.zip asks8_253).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa54125,
  0x0,
  0x0,
  0x0,
  0x3d,
  0x0,
  0x0,
  0x0,
  0x41,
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
  0xa68d3900a5410000a7429da68da5413925,
  0x0,
  0x0,
  0xa52541] = true := by decide +kernel

theorem verified8_253 : Complete ledger (pack8_253.zip asks8_253) :=
    (severalTenRequests k8_253_0
    (endOf ledger))
end DFlat.Cartwheel

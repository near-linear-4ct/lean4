import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_10

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_340_0 : manyTenRequests ledger ((pack8_340.zip asks8_340).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0xa88d3a25423ea73d00000000a88d3a9a3ea73da525410000003da68d3e0000003da942a68d3e250000aa8ea73da68d3ea5254139,
  0xa68da5413925,
  0x0,
  0x0,
  0x41,
  0x913da54125,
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
  0xa699422500a525413da739,
  0xa63da5412539,
  0x0,
  0x0,
  0x3d0000a78d3ea63d390000a6393da52541,
  0xa5413925,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_340 : Complete ledger (pack8_340.zip asks8_340) :=
    (severalTenRequests k8_340_0
    (endOf ledger))
end DFlat.Cartwheel

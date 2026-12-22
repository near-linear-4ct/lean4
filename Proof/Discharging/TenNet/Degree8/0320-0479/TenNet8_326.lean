import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_10

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_326_0 : manyTenRequests ledger ((pack8_326.zip asks8_326).drop 0) [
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
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x410000a525413d0000a54125a68539,
  0x8539,
  0x0,
  0x0,
  0x4100000000a525413e85390000a5254100a685393d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_326 : Complete ledger (pack8_326.zip asks8_326) :=
    (severalTenRequests k8_326_0
    (endOf ledger))
end DFlat.Cartwheel

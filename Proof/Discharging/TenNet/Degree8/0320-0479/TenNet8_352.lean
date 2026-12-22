import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_11

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_352_0 : manyTenRequests ledger ((pack8_352.zip asks8_352).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x41000000a83aa699422500a699a525413da739,
  0xa5412500a63d00a742a63da5412539,
  0x25,
  0x0,
  0xa78d3a3d0000a88d3ea63d39000000a88d393e0000a78d3aa6393da52541,
  0xa63d8da5413925,
  0x0,
  0x0,
  0x0,
  0x8d25,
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
  0x0] = true := by decide +kernel

theorem verified8_352 : Complete ledger (pack8_352.zip asks8_352) :=
    (severalTenRequests k8_352_0
    (endOf ledger))
end DFlat.Cartwheel

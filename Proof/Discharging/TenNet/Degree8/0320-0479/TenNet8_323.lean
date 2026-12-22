import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_10

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_323_0 : manyTenRequests ledger ((pack8_323.zip asks8_323).drop 0) [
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
  0x0,
  0x0,
  0xa52541000000a699422500a525413d000000a6993d410000a7423da54125a88539,
  0x8525000000a541258539,
  0x25,
  0x0,
  0xa52541000000a525413e000000a525413e85390000a525410000a52541a685393d,
  0x3925,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_323 : Complete ledger (pack8_323.zip asks8_323) :=
    (severalTenRequests k8_323_0
    (endOf ledger))
end DFlat.Cartwheel

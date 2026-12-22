import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_26

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_837_0 : manyTenRequests ledger ((pack8_837.zip asks8_837).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x25,
  0x0,
  0xa58d393d000000a58d393d41000000a58d393d0000a6993d0000a78d3e00a58da6993d3941000000a8393d0000a6993da93941425125,
  0x25,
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
  0x25,
  0x0,
  0x393d41000000393e0000393d00000000393e0000393d425125,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_837 : Complete ledger (pack8_837.zip asks8_837) :=
    (severalTenRequests k8_837_0
    (endOf ledger))
end DFlat.Cartwheel

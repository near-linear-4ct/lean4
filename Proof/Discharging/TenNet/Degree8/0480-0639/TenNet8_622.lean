import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_19

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_622_0 : manyTenRequests ledger ((pack8_622.zip asks8_622).drop 0) [
  0x3d00009d000099a6913d41250000003d00003900a6913d41250000003d0000390000009d913d41260000390000009d913d00009d00009da58d390000009d99a6913d41253135,
  0x39,
  0x39,
  0x3531,
  0x9d41,
  0x0,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0xa741263d39000000a83d3a4100a942a63da5413925,
  0xa5393d4125,
  0x0,
  0xa58d393d00000000a89aa6998d393e00a6990000af26a6998ea58d393d41000000aa423e390000ae8d3aab393d00000000ad8d3a9a3e000000ac8135a699a78d3a3da9394125,
  0xa53d8d00a63d00009da53d8d41393a25,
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
  0x8539,
  0x39] = true := by decide +kernel

theorem verified8_622 : Complete ledger (pack8_622.zip asks8_622) :=
    (severalTenRequests k8_622_0
    (endOf ledger))
end DFlat.Cartwheel

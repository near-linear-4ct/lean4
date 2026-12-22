import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_17

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_563_0 : manyTenRequests ledger ((pack8_563.zip asks8_563).drop 0) [
  0x0,
  0x3d,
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
  0x3e8d91a739a551a6992541,
  0x913d4126000000913d000000008d3e91000000008d3e919d0000009d99a5913d4125,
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
  0xa741263d39000000a83d3a4100a942a63da5413925,
  0xa5393d4125,
  0x0,
  0xa58d393d00000000a89aa6998d393e00a6990000af26a6998ea58d393d41000000aa423e390000ae8d3aab393d00000000ad8d3a9a3e0000ac81a699a78d3a3da9394125,
  0xa53d8d00a63d00009da53d8d41393a25,
  0x0] = true := by decide +kernel

theorem verified8_563 : Complete ledger (pack8_563.zip asks8_563) :=
    (severalTenRequests k8_563_0
    (endOf ledger))
end DFlat.Cartwheel

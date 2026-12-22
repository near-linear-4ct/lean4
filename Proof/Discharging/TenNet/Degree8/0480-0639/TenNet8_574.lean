import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_17

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_574_0 : manyTenRequests ledger ((pack8_574.zip asks8_574).drop 0) [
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
  0x39,
  0x0,
  0x8d2541000000850000a5999aa6852541393e0000000085008d2541000000a59925410000a599a6254185393d,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_574 : Complete ledger (pack8_574.zip asks8_574) :=
    (severalTenRequests k8_574_0
    (endOf ledger))
end DFlat.Cartwheel

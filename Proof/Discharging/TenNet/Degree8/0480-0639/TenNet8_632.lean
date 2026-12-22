import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_19

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_632_0 : manyTenRequests ledger ((pack8_632.zip asks8_632).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0xa69942250000a59926000000aa8d3aa5993d0000a93da5993e00a8a93da5993e8d91a7392541,
  0x3d00009d00009900009d913d412600009d00009900009d913d0000003e00a58d39910000003900003900a5398d3e919d0000a7398d0000a7398da69d99a8913d4125,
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
  0xa741260000009da741263d390000a83d3a00000099a83d3a4100a942a63da5413925,
  0x3d000000a5393d4125,
  0x0,
  0xa58d393d0000a6990000a6992600a99aa6998d393e00000000a881268d3aa69900a69900b026a6998ea58d393d41000000ab423e390000af8d3aac393d00000000a699ae8d3a9a3e00a6990000b18235ad81a699a78d3a3daa394125,
  0xa53d8d3900000000a73d8d41000000993d00a53d8d00a89da63d00a93ea89da53d8d41393a25,
  0x0,
  0x0,
  0xa551a6994125,
  0x398d25,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_632 : Complete ledger (pack8_632.zip asks8_632) :=
    (severalTenRequests k8_632_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_23

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_744_0 : manyTenRequests ledger ((pack8_744.zip asks8_744).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x9d4100000000919d413d6d005d2e690000009d4100000000919d413d00009d000000269d41000091000091000099000026919d413d692d,
  0x0,
  0x0,
  0x2d41,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x4100000000692d3d39,
  0x0,
  0xa58d393d0000a6993d000000af9aa6998d3e0000ad258ea58da6993d39410000000000aa99428d3e39000000ac998ea58d393d0000a6993e000000a9258d3aa6993d0000a69900af9aa6998d3e000000ab812ead258ea58da6993d3941690000000000aa99428d3e39000000ac998ea58d393d0000a6993e000000a9258d3aa6993d0000a69900af9aa6998d3e0000ab81ad258ea58da6993d39410000000000aa99428d3e39000000a7998d3a0000ac998ea58d393d0000a6993e000000a89aa9258d3aa6993d00000000b08e259aa69900ae25af9aa6998d3e0000a89a2500a89aab81ad258ea58da6993d3941692d,
  0x693900000000a53d8d39692d,
  0x0,
  0x0,
  0x692d41,
  0x692d,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_744 : Complete ledger (pack8_744.zip asks8_744) :=
    (severalTenRequests k8_744_0
    (endOf ledger))
end DFlat.Cartwheel

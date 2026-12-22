import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_20

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_645_0 : manyTenRequests ledger ((pack8_645.zip asks8_645).drop 0) [
  0xa69942250000a5992600003da599000000a93da5993e9100aa3da8918d3aa7392541,
  0x3d00009d00009900009d913d412600009d00009900009d913d0000003900003900a5398d3e910000003900003900a5398d3e919d0000a7398d0000a7398da69d99a8913d4125,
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
  0x3500003579390000350000357900003500003579a63da5413925,
  0x3d000000a5393d4125,
  0x0,
  0xa58d393d0000a6990000a6992600a89aa6998d393e000000000079358d3aa69900a6990000007935a6998ea58d393d41000000aa423e390000ad8d3aab393d0000000000007935ac8d3a9a3e00a6990000a6990000827935a78d3a3da9394125,
  0x79353900000000793500000000a53d8d410000827935393a25,
  0x0,
  0x0,
  0x794125,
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
  0x350000390085003525] = true := by decide +kernel

theorem verified8_645 : Complete ledger (pack8_645.zip asks8_645) :=
    (severalTenRequests k8_645_0
    (endOf ledger))
end DFlat.Cartwheel

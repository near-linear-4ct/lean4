import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_28

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_908_0 : manyTenRequests ledger ((pack8_908.zip asks8_908).drop 0) [
  0x0,
  0x0,
  0x25,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x3d000000513925,
  0x0,
  0x3d000000a9393d7935000000a699393d000000a58d393d0000a9393d793541000000000000a6993d393e417900000000a6993d39410000a9393d0000a6993d0000a78d3ea93d39417935000000a83d393500000000aa39413e790000aa39410000a8393d0000a6993daa39417935425125,
  0x257935,
  0x0,
  0x0,
  0x5125,
  0x5125,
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
  0x41000000425125,
  0x0] = true := by decide +kernel

theorem verified8_908 : Complete ledger (pack8_908.zip asks8_908) :=
    (severalTenRequests k8_908_0
    (endOf ledger))
end DFlat.Cartwheel

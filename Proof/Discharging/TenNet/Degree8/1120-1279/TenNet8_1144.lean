import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_35

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1144_0 : manyTenRequests ledger ((pack8_1144.zip asks8_1144).drop 0) [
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
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x7900000000a73d394179350000000000a6993d394100000000a6993d394131350000000000a6993d39413e0000a7393d0000a6993d000000a6998d3ea73d394135792d000000000000a6993d39413e7900000000a6993d39410000a7393d0000a6993d000000a6998d3ea73d394179350000000000a6993d39413e0000003d00003d00a69900a6993d39413e79000000a58d393d0000a6993d000000a6998d3e00a58da6993d39410000a7393d0000a6993d0000000082a6998d3ea73d394179352d69,
  0x79353a0000006900002d793539,
  0x0,
  0x0,
  0x2d00002d6941,
  0x8d39,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1144 : Complete ledger (pack8_1144.zip asks8_1144) :=
    (severalTenRequests k8_1144_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_35

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1137_0 : manyTenRequests ledger ((pack8_1137.zip asks8_1137).drop 0) [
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
  0x3d0000000000a5992e75413e00000000a599412e753d31,
  0x0,
  0x0,
  0x0,
  0x3d2e7531,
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
  0xa58d393d0000a6993d000000ad9aa6998d3e0000ab818ea58da6993d39410000000000aa99428d3e39000000a8998d3a0000ac998ea58d393d0000a6993e000000b169a99a8d3aa6993d000000ae819aa69900a781ad9aa6998d3e00b06900af5dab81b0698ea58da6993d39412d2e,
  0xa53d8d2d392e] = true := by decide +kernel

theorem verified8_1137 : Complete ledger (pack8_1137.zip asks8_1137) :=
    (severalTenRequests k8_1137_0
    (endOf ledger))
end DFlat.Cartwheel

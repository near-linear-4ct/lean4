import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_24

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_798_0 : manyTenRequests ledger ((pack8_798.zip asks8_798).drop 0) [
  0x0,
  0x0,
  0x2941,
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
  0x293d39,
  0x0,
  0xa58d393d5d4100000000a58d393d000000a6993d0000a78d3e00a58da6993d392a415d25000000422551000000a58d393d0000a6993d000000a7258d3e0000005125a58da6993d394129,
  0x510029,
  0x0,
  0x0,
  0x2941,
  0x29] = true := by decide +kernel

theorem verified8_798 : Complete ledger (pack8_798.zip asks8_798) :=
    (severalTenRequests k8_798_0
    (endOf ledger))
end DFlat.Cartwheel

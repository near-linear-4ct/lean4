import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_25

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_822_0 : manyTenRequests ledger ((pack8_822.zip asks8_822).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa58d393d0000a6993d000000a6998d3e00a58da6993d3941,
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
  0x85393e4100000085393d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_822 : Complete ledger (pack8_822.zip asks8_822) :=
    (severalTenRequests k8_822_0
    (endOf ledger))
end DFlat.Cartwheel

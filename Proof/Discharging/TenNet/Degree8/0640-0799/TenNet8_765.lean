import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_23

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_765_0 : manyTenRequests ledger ((pack8_765.zip asks8_765).drop 0) [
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
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa58d393d0000a6993d000000a89aa6998d3e0000a7258ea58da6993d3941,
  0x0] = true := by decide +kernel

theorem verified8_765 : Complete ledger (pack8_765.zip asks8_765) :=
    (severalTenRequests k8_765_0
    (endOf ledger))
end DFlat.Cartwheel

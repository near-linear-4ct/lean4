import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_31

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_995_0 : manyTenRequests ledger ((pack8_995.zip asks8_995).drop 0) [
  0x2d,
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
  0xa6993d3941000000a58d393d0000a6993d000000a6998d3e00a58da6993d394161000000a58d393d0000a6993d000000a6998d3e00a58da6993d3941000000a58d393d0000a6993d000000a89aa6998d3e0000a7258ea58da6993d3941612d,
  0x2d,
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
  0x0] = true := by decide +kernel

theorem verified8_995 : Complete ledger (pack8_995.zip asks8_995) :=
    (severalTenRequests k8_995_0
    (endOf ledger))
end DFlat.Cartwheel

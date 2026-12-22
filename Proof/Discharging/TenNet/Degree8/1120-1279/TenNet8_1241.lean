import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_38

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1241_0 : manyTenRequests ledger ((pack8_1241.zip asks8_1241).drop 0) [
  0x0,
  0x0,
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
  0xa599413e0000a599413d,
  0x0,
  0x0,
  0x0,
  0x35,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1241 : Complete ledger (pack8_1241.zip asks8_1241) :=
    (severalTenRequests k8_1241_0
    (endOf ledger))
end DFlat.Cartwheel

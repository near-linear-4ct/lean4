import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_19

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_623_0 : manyTenRequests ledger ((pack8_623.zip asks8_623).drop 0) [
  0x0,
  0x8d2541000000850000a5999aa6852541393e0000000085008d2541000000a59925410000a599a6254185393d,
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
  0x3d,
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

theorem verified8_623 : Complete ledger (pack8_623.zip asks8_623) :=
    (severalTenRequests k8_623_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_19

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_625_0 : manyTenRequests ledger ((pack8_625.zip asks8_625).drop 0) [
  0x0,
  0x0,
  0x0,
  0xa5413925,
  0x25,
  0x0,
  0xa58d393d410000a8393d000000a68d3a3da7394125,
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
  0x39,
  0x39,
  0x0,
  0xa5852541393e000000008d2541000000a5254185393d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_625 : Complete ledger (pack8_625.zip asks8_625) :=
    (severalTenRequests k8_625_0
    (endOf ledger))
end DFlat.Cartwheel

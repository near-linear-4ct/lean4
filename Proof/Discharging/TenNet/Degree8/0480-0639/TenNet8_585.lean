import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_18

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_585_0 : manyTenRequests ledger ((pack8_585.zip asks8_585).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x85003500000079390085000000a58539413525,
  0x3d0000008500354125,
  0x0,
  0xa68da5999a3925413e0000a5990000003139a59925413d00003d850000000000a78525413e39000000008d2541000000a7254185393d35,
  0x35,
  0x0,
  0x0,
  0x3900910035,
  0x3581,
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
  0x0] = true := by decide +kernel

theorem verified8_585 : Complete ledger (pack8_585.zip asks8_585) :=
    (severalTenRequests k8_585_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_29

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_943_0 : manyTenRequests ledger ((pack8_943.zip asks8_943).drop 0) [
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
  0xa58d393d2925000000a58d393d00000000a78d393e00a699a8393d292541,
  0x25,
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
  0x393d000000000085393e250000a599253d41,
  0x0] = true := by decide +kernel

theorem verified8_943 : Complete ledger (pack8_943.zip asks8_943) :=
    (severalTenRequests k8_943_0
    (endOf ledger))
end DFlat.Cartwheel

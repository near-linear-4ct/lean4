import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_21

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_673_0 : manyTenRequests ledger ((pack8_673.zip asks8_673).drop 0) [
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
  0xa58d393d410000a8393d000000a68d3a3da7394125,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_673 : Complete ledger (pack8_673.zip asks8_673) :=
    (severalTenRequests k8_673_0
    (endOf ledger))
end DFlat.Cartwheel

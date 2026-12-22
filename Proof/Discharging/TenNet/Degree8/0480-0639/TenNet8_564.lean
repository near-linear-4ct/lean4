import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_17

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_564_0 : manyTenRequests ledger ((pack8_564.zip asks8_564).drop 0) [
  0x0,
  0x0,
  0x8d25,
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
  0x8525000000a541258539,
  0x2539,
  0x0,
  0x859a008d254100000085250000a699850000a88da6999aa9852541393e0000a6990000a69985a78d25410000a69900a551a69925410000008e2500a699a9254185393d,
  0x3925,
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

theorem verified8_564 : Complete ledger (pack8_564.zip asks8_564) :=
    (severalTenRequests k8_564_0
    (endOf ledger))
end DFlat.Cartwheel

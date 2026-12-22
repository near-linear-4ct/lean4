import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_32

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1043_0 : manyTenRequests ledger ((pack8_1043.zip asks8_1043).drop 0) [
  0x0,
  0x0,
  0x0,
  0x81350000009100003d8135310000009100009981350000990075000000393d00003d91000000913da5998135314132,
  0x8100003539,
  0x0,
  0x0,
  0x35,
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

theorem verified8_1043 : Complete ledger (pack8_1043.zip asks8_1043) :=
    (severalTenRequests k8_1043_0
    (endOf ledger))
end DFlat.Cartwheel

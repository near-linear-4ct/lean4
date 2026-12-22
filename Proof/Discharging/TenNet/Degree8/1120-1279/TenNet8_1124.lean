import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_35

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1124_0 : manyTenRequests ledger ((pack8_1124.zip asks8_1124).drop 0) [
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
  0xa5993d39413e7900000000a5993d39410000a6393d0000a5993d000000a5998d3ea63d39417935,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1124 : Complete ledger (pack8_1124.zip asks8_1124) :=
    (severalTenRequests k8_1124_0
    (endOf ledger))
end DFlat.Cartwheel

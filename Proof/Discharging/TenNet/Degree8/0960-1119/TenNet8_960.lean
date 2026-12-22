import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_30

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_960_0 : manyTenRequests ledger ((pack8_960.zip asks8_960).drop 0) [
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
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa68d393d0000a7993d000000ae9aa7998d3e0000ac258ea68da7993d39410000000000aa99428d3e39000000a8998d3a0000ab998ea68d393d0000a7993e000000a9258d3aa7993d0000000000a55d29259aa79900ad25ae9aa7998d3e000000a55d252900af69ac258ea68da7993d39412d2e,
  0xa53d8d292d392e,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_960 : Complete ledger (pack8_960.zip asks8_960) :=
    (severalTenRequests k8_960_0
    (endOf ledger))
end DFlat.Cartwheel

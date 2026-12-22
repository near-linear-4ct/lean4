import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_35

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1131_0 : manyTenRequests ledger ((pack8_1131.zip asks8_1131).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa68d393d0000a7993d000000a7998d3e00a68da7993d39410000000000a999428d3e39000000ab998ea68d393d0000a7993e000000a89a8d3aa7993d0000a79900ac9aa7998d3e0000a55daa818ea68da7993d39412d,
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
  0x8d410000a59900a5998541393e0000a599410000a599410000a5994185393d,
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

theorem verified8_1131 : Complete ledger (pack8_1131.zip asks8_1131) :=
    (severalTenRequests k8_1131_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_16

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_528_0 : manyTenRequests ledger ((pack8_528.zip asks8_528).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x5d85250000005d250000005da541258539,
  0x41000000852539,
  0x0,
  0x3941250000008d000000005d859a0000a5999a8d254100000000a79942852500a59900a59985000000a599290000a599295d9aa9852541393e0000008d2500a59900a59900005da59985a88d2541000000a699422500a5990000290000295da599254100000000a642998e2500008ea599a9254185393d,
  0x853925,
  0x0,
  0x0,
  0x5d4125,
  0x3d25,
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
  0x290000295d9a25413e0000a59900005da59925413d,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_528 : Complete ledger (pack8_528.zip asks8_528) :=
    (severalTenRequests k8_528_0
    (endOf ledger))
end DFlat.Cartwheel

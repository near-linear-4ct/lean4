import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_16

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_527_0 : manyTenRequests ledger ((pack8_527.zip asks8_527).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x5d3925,
  0x0,
  0x5d2500005d0000002d290000a5990051295d2541,
  0x290000295d0000003d00009d000099a6913d412900005100003d000000913da55141295d25,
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
  0x290000295d390000290000295d0000290000295da541a63d3925,
  0x3d000000a5393d4125,
  0x0,
  0xa58d393d0000a6990000a6992600a89aa6998d393e000000005d8d3aa69900a69900ae26a6998ea58d393d41000000aa423e390000ad8d3aab393d00000000005dac8d3a9a3e00a6990000290000295da699a78d3a3da9394125,
  0x5d390000005d0000290000295d000000a53d8d29000000a53d8d295d41393a25,
  0x0,
  0x0,
  0x5d4125,
  0x398d25,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_527 : Complete ledger (pack8_527.zip asks8_527) :=
    (severalTenRequests k8_527_0
    (endOf ledger))
end DFlat.Cartwheel

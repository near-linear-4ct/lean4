import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_27

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_877_0 : manyTenRequests ledger ((pack8_877.zip asks8_877).drop 0) [
  0x0,
  0x25,
  0x31,
  0x0,
  0x0,
  0x3925,
  0x0,
  0xa58d393d00000000a6998d393e00a6990000a6998ea58d393d41000000a58d393d0000a6993d0000a88d3e00a78ea58da6993d39410000a93d390000a9393d0000a6993daa3941425125,
  0x5125,
  0x0,
  0x0,
  0x25,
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
  0x25,
  0x0,
  0x3d000000393e0000a599393d4100000000008541393e00000085393d0000000000008541393e00000085393d425125,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_877 : Complete ledger (pack8_877.zip asks8_877) :=
    (severalTenRequests k8_877_0
    (endOf ledger))
end DFlat.Cartwheel

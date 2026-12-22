import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_26

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_834_0 : manyTenRequests ledger ((pack8_834.zip asks8_834).drop 0) [
  0x0,
  0x0,
  0x4100003d0000003d425125,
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
  0x5125,
  0x25,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x413d00005100000000413d513925,
  0x0,
  0xab99518d3e3900000000518d3a000000ad99518ea68d393d0000a79900a79900b09aa7998d393e00000000518d3aa79900a79900ac8100ac8151a7998ea68d393d4100000000b18d423e39000000a8998d3a0000ad998ea68d393d0000a7993e0000aa8d3aa7993d000000b2819aa799af8d3e0000a58135a799ae8ea68d3d39410000b33d39000000b18d3e3900a999b3393d0000a7993e0000aa8d3aa7993db43941425125,
  0xa53d8d26513900000000a53d8d393a0000000042000042a53d8d393a5125,
  0x25,
  0x0,
  0x425125,
  0x390000008d5125,
  0x0] = true := by decide +kernel

theorem verified8_834 : Complete ledger (pack8_834.zip asks8_834) :=
    (severalTenRequests k8_834_0
    (endOf ledger))
end DFlat.Cartwheel

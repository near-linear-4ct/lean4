import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_26

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_855_0 : manyTenRequests ledger ((pack8_855.zip asks8_855).drop 0) [
  0x0,
  0x0,
  0x0,
  0x353d410000005135000035000000a5813d3600a58135513925,
  0x35,
  0xb08d3e35390000ac35393d00000000b08d3e3539000000af8136ac35393d51000000a7993500a79900a581a799b08d3539000000ae8d3aa799350000af8136a799ac35393d3e410000000000ae8d3a353d00000000a99942b08d3e3500a68dac353d390000a7993d0000a799ab8d3e00af81a7993d390000a7993e0000aa8d3aa7993d00a58100a581a799b08d3eac3d39354136000000a58135ad3d3900000000a999b08d3e35390000a89935ad393d00000000a7993e3500a7990000aa8d3aa799353db1393641425125,
  0xa5813539000000a5813935000000a58139355125,
  0x25,
  0x0,
  0x4100000000a5993536410000000000a599353641425125,
  0x2500002500000051258d39,
  0x0,
  0x0,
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
  0x3d4100003d0000003d425125,
  0x0,
  0x0,
  0x0,
  0x425125,
  0x39,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_855 : Complete ledger (pack8_855.zip asks8_855) :=
    (severalTenRequests k8_855_0
    (endOf ledger))
end DFlat.Cartwheel

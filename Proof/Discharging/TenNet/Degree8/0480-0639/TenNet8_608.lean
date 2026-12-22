import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_19

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_608_0 : manyTenRequests ledger ((pack8_608.zip asks8_608).drop 0) [
  0xb58d3e3539000000b28136ac35393d000000a58139350000a79935000000a88d8136a79900a581a799b58d353900a7990000b08d3aa799350000a68db28136a799ac35393d3e4100000000a9993e42350000ad423e00a58100ad42b18d3e3539000000b481b08d3a35af393d00000000b33a8d9a3e0000a799aa8d3a3dab39ae354125,
  0xa681353900000000a88dab41813a35000000a78da94181360000a551aa4182a681353925,
  0xa581393525,
  0x0,
  0xa5992635364100000000a6994235360000000000a77581823936000000003d8d91000000913d81a839354125,
  0x8135250000000000003d41352536000000000000a53d41823525368d39,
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
  0xa78da6999a25413e0000a69900a551a69925413d,
  0x0,
  0x0,
  0x0,
  0x3d00003d914125,
  0x39,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_608 : Complete ledger (pack8_608.zip asks8_608) :=
    (severalTenRequests k8_608_0
    (endOf ledger))
end DFlat.Cartwheel

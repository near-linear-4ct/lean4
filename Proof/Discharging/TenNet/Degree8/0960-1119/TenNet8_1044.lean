import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_32

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1044_0 : manyTenRequests ledger ((pack8_1044.zip asks8_1044).drop 0) [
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
  0x0,
  0x0,
  0xa899428d3e39000000a9998ea58d393d0000a6993e000000a7258d3aa6993d0000a69900ab9aa6998d3e0000aa258ea58da6993d3941,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1044 : Complete ledger (pack8_1044.zip asks8_1044) :=
    (severalTenRequests k8_1044_0
    (endOf ledger))
end DFlat.Cartwheel

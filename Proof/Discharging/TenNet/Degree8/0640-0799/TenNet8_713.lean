import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_22

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_713_0 : manyTenRequests ledger ((pack8_713.zip asks8_713).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x39,
  0x0,
  0xa899428d3e39000000aa998ea58d393d0000a6993e000000a7258d3aa6993d0000a69900ab9aa6998d3e0000a981ac258ea58da6993d3941,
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
  0x39,
  0x0,
  0x390000008d00a59900a59985393e4100000085390000008539a599413d,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_713 : Complete ledger (pack8_713.zip asks8_713) :=
    (severalTenRequests k8_713_0
    (endOf ledger))
end DFlat.Cartwheel

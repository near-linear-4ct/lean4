import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_21

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_701_0 : manyTenRequests ledger ((pack8_701.zip asks8_701).drop 0) [
  0x0,
  0x0,
  0x3d39,
  0x0,
  0xaa99428d3e39000000a7998d3a0000ac998ea58d393d0000a6993e000000a89aa9258d3aa6993d00000000ae8e259aa69900b025ad9aa6998d3e00af2500a89aab81af258ea58da6993d3941,
  0xa53d8d39,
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
  0x85390000a599008d00a5990000008e9aa59985393e41000000008e853900008d0000a69a8539a599413d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_701 : Complete ledger (pack8_701.zip asks8_701) :=
    (severalTenRequests k8_701_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_22

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_710_0 : manyTenRequests ledger ((pack8_710.zip asks8_710).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa599000000a73d39910000003e91a6398da5992541,
  0x9d0000913d00000000008d3e9100269d0000910000990000a58d390026919d3d41,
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
  0x0] = true := by decide +kernel

theorem verified8_710 : Complete ledger (pack8_710.zip asks8_710) :=
    (severalTenRequests k8_710_0
    (endOf ledger))
end DFlat.Cartwheel

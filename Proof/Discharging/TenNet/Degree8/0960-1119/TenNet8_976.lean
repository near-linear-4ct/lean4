import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_30

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_976_0 : manyTenRequests ledger ((pack8_976.zip asks8_976).drop 0) [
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
  0x0,
  0xa6993d39413e0000003d00003d00a69900a6993d39413e79000000a58d393d0000a6993d000000a6998d3e00a58da6993d39410000a7393d0000a6993d0000000082a6998d3ea73d39417935,
  0x35,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_976 : Complete ledger (pack8_976.zip asks8_976) :=
    (severalTenRequests k8_976_0
    (endOf ledger))
end DFlat.Cartwheel

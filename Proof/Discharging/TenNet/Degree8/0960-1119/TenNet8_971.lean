import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_30

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_971_0 : manyTenRequests ledger ((pack8_971.zip asks8_971).drop 0) [
  0x0,
  0xa6993d39416900000000a6993d3941000000a58d393d0000a6993d000000a6998d3e00a58da6993d3941692d,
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
  0x8d410000a59900a5998541393e0000a599410000a599410000a5994185393d,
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
  0x0] = true := by decide +kernel

theorem verified8_971 : Complete ledger (pack8_971.zip asks8_971) :=
    (severalTenRequests k8_971_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_35

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1140_0 : manyTenRequests ledger ((pack8_1140.zip asks8_1140).drop 0) [
  0x0,
  0xa6993d3941000000a58d393d0000a6993d000000a79aa6998d3e0000a8698ea58da6993d39412d2e,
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
  0xa5998541393e0000a59941000000a5994185393d,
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
  0x0] = true := by decide +kernel

theorem verified8_1140 : Complete ledger (pack8_1140.zip asks8_1140) :=
    (severalTenRequests k8_1140_0
    (endOf ledger))
end DFlat.Cartwheel

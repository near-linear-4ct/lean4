import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_31

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1011_0 : manyTenRequests ledger ((pack8_1011.zip asks8_1011).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa58d393d00000000a6993d393e0000a6993d000000a89aa6998d3e0000a7258ea58da6993d39354100003579000000000000a6993d39413e7900000000a6993d3941000000aa3d3941a975793531,
  0x790031,
  0x0,
  0x0,
  0x31,
  0x31,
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
  0x3d00350000003d398500003d31,
  0x31,
  0x0,
  0x0,
  0x3175,
  0x75,
  0x0] = true := by decide +kernel

theorem verified8_1011 : Complete ledger (pack8_1011.zip asks8_1011) :=
    (severalTenRequests k8_1011_0
    (endOf ledger))
end DFlat.Cartwheel

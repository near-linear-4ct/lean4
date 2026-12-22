import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_23

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_754_0 : manyTenRequests ledger ((pack8_754.zip asks8_754).drop 0) [
  0x0,
  0xa899428d3e39000000aa998ea58d393d0000a6993e000000a7258d3aa6993d0000a69900ac9aa6998d3e0000a981ab258ea58da6993d3941,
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
  0xa59985393e410000a59941000000a5994185393d,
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

theorem verified8_754 : Complete ledger (pack8_754.zip asks8_754) :=
    (severalTenRequests k8_754_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_25

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_820_0 : manyTenRequests ledger ((pack8_820.zip asks8_820).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x85393e4100000085393d,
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
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_820 : Complete ledger (pack8_820.zip asks8_820) :=
    (severalTenRequests k8_820_0
    (endOf ledger))
end DFlat.Cartwheel

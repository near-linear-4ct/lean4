import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_25

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_800_0 : manyTenRequests ledger ((pack8_800.zip asks8_800).drop 0) [
  0x0,
  0x0,
  0x2941,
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
  0x293e410000a599413d,
  0x0,
  0x0,
  0x0,
  0x2941,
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

theorem verified8_800 : Complete ledger (pack8_800.zip asks8_800) :=
    (severalTenRequests k8_800_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_25

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_803_0 : manyTenRequests ledger ((pack8_803.zip asks8_803).drop 0) [
  0x0,
  0x0,
  0xa59925353641,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa88d259aa5993e410000a6429900a79aa599413d,
  0x0,
  0x0,
  0x0,
  0x81000000913500000099358141,
  0x39,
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
  0x3d,
  0x0] = true := by decide +kernel

theorem verified8_803 : Complete ledger (pack8_803.zip asks8_803) :=
    (severalTenRequests k8_803_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_29

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_951_0 : manyTenRequests ledger ((pack8_951.zip asks8_951).drop 0) [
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
  0xa599413e0000a599413d,
  0x0,
  0x0,
  0x0,
  0x3d,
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
  0xa599413e0000a599413d,
  0x0,
  0x0,
  0x0,
  0x3d] = true := by decide +kernel

theorem verified8_951 : Complete ledger (pack8_951.zip asks8_951) :=
    (severalTenRequests k8_951_0
    (endOf ledger))
end DFlat.Cartwheel

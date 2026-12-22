import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_30

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_963_0 : manyTenRequests ledger ((pack8_963.zip asks8_963).drop 0) [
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
  0x9d41,
  0x0,
  0x0,
  0xa575253541,
  0x41,
  0x0,
  0x0,
  0xa58139360000a5813935] = true := by decide +kernel

theorem verified8_963 : Complete ledger (pack8_963.zip asks8_963) :=
    (severalTenRequests k8_963_0
    (endOf ledger))
end DFlat.Cartwheel

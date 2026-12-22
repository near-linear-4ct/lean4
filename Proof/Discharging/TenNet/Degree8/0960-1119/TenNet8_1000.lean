import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_31

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1000_0 : manyTenRequests ledger ((pack8_1000.zip asks8_1000).drop 0) [
  0x913d00000000913d32000000006a3100000000006a3141913d32612d,
  0x0,
  0x0,
  0x0,
  0x2d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa599413e0000a599413d00000000a599320000a5993261413e000000a5994132000000a5994132613d2d,
  0x0,
  0x0,
  0x0,
  0x3d0000003d3200000000913d32612d,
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

theorem verified8_1000 : Complete ledger (pack8_1000.zip asks8_1000) :=
    (severalTenRequests k8_1000_0
    (endOf ledger))
end DFlat.Cartwheel

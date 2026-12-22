import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_37

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1214_0 : manyTenRequests ledger ((pack8_1214.zip asks8_1214).drop 0) [
  0x0,
  0x764135366d31,
  0x8d3931,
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
  0x6d31,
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
  0x0] = true := by decide +kernel

theorem verified8_1214 : Complete ledger (pack8_1214.zip asks8_1214) :=
    (severalTenRequests k8_1214_0
    (endOf ledger))
end DFlat.Cartwheel

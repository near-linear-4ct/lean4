import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_35

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1145_0 : manyTenRequests ledger ((pack8_1145.zip asks8_1145).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x35008500003d69000000002da599413e00002d00002da599413d31,
  0x31,
  0x0,
  0x0,
  0x9100690035,
  0x81,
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

theorem verified8_1145 : Complete ledger (pack8_1145.zip asks8_1145) :=
    (severalTenRequests k8_1145_0
    (endOf ledger))
end DFlat.Cartwheel

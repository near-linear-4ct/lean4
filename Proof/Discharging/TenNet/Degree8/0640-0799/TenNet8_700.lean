import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_21

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_700_0 : manyTenRequests ledger ((pack8_700.zip asks8_700).drop 0) [
  0x0,
  0x0,
  0x0,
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
  0x0,
  0x0,
  0x0,
  0xa599000000a73d39910000003e91a6398da5992541,
  0x9d0000913d00000000008d3e9100269d0000910000990000a58d390026919d3d41,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_700 : Complete ledger (pack8_700.zip asks8_700) :=
    (severalTenRequests k8_700_0
    (endOf ledger))
end DFlat.Cartwheel

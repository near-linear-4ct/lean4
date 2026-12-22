import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_17

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_547_0 : manyTenRequests ledger ((pack8_547.zip asks8_547).drop 0) [
  0x0,
  0x5125,
  0x25,
  0x0,
  0xa5990000005d9a000000a5999a5d2925413e00000051250000005d250000a6255d29413d,
  0x0,
  0x0,
  0x0,
  0x5d29,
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
  0x2925413e00000029413d,
  0x0,
  0x0,
  0x0,
  0x29,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_547 : Complete ledger (pack8_547.zip asks8_547) :=
    (severalTenRequests k8_547_0
    (endOf ledger))
end DFlat.Cartwheel

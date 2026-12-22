import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_16

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_542_0 : manyTenRequests ledger ((pack8_542.zip asks8_542).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x5d2925413e000000005d29413d,
  0x0,
  0x0,
  0x0,
  0x29,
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
  0x29] = true := by decide +kernel

theorem verified8_542 : Complete ledger (pack8_542.zip asks8_542) :=
    (severalTenRequests k8_542_0
    (endOf ledger))
end DFlat.Cartwheel

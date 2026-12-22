import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_16

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_539_0 : manyTenRequests ledger ((pack8_539.zip asks8_539).drop 0) [
  0x3d25,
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
  0x0] = true := by decide +kernel

theorem verified8_539 : Complete ledger (pack8_539.zip asks8_539) :=
    (severalTenRequests k8_539_0
    (endOf ledger))
end DFlat.Cartwheel

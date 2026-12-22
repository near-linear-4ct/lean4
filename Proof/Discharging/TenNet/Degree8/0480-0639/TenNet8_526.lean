import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_16

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_526_0 : manyTenRequests ledger ((pack8_526.zip asks8_526).drop 0) [
  0x0,
  0x0,
  0x0,
  0x290000295d9a25413e0000a59900005da59925413d,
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
  0x5d9a25413e000000a59925413d,
  0x0,
  0x0,
  0x0,
  0x3d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_526 : Complete ledger (pack8_526.zip asks8_526) :=
    (severalTenRequests k8_526_0
    (endOf ledger))
end DFlat.Cartwheel

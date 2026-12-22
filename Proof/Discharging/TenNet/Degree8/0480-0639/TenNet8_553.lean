import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_17

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_553_0 : manyTenRequests ledger ((pack8_553.zip asks8_553).drop 0) [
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
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x29,
  0x0,
  0x512500002900005d0000a59900515d292541,
  0x5d2900005d0000000000913d415d29a55125,
  0x0] = true := by decide +kernel

theorem verified8_553 : Complete ledger (pack8_553.zip asks8_553) :=
    (severalTenRequests k8_553_0
    (endOf ledger))
end DFlat.Cartwheel

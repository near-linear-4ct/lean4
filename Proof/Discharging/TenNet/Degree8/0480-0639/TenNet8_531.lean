import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_16

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_531_0 : manyTenRequests ledger ((pack8_531.zip asks8_531).drop 0) [
  0x290000000051a79942250000005d29a699000051000051a699000000a98d392aa551a6995d9a000000a551a98d39a6999a000051aba6999a5d2925413e00002900005d00aa5d29a55125000051a699000051a6990000a89a2aa551a6995d2500a69900002da551a699250000005126a699aa255d29413d,
  0x29005125,
  0x0,
  0x0,
  0x5d412500000000005d2541913d0000000000913d4125000000994100003d00009100a5913d41255d29,
  0x5125,
  0x0,
  0x0,
  0x29,
  0x41,
  0x0,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0x29005125,
  0x4125,
  0x0,
  0xa699422500a599000000a5995d9a0000a5999a00a8a5999a5d2925413e0000002900512500a5990000a5995d250000a5992500a599a7255d29413d,
  0x0,
  0x0,
  0x0,
  0x913d000000003d41250000000000913d41255d29,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_531 : Complete ledger (pack8_531.zip asks8_531) :=
    (severalTenRequests k8_531_0
    (endOf ledger))
end DFlat.Cartwheel

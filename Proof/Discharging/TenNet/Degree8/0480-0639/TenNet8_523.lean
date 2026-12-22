import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_16

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_523_0 : manyTenRequests ledger ((pack8_523.zip asks8_523).drop 0) [
  0x31,
  0x0,
  0x5d0031,
  0x41005d0031,
  0x31,
  0x0,
  0x5d00000051252d,
  0x2d0000002d4125,
  0x0,
  0x31a5999a25413e0000a599000031a59925413d00003d5d000000a5990000005d9a00000000619a5d2925413e00000051250000005d250000a6255d29413d2d,
  0x2d,
  0x0,
  0x0,
  0x3d005d0000005d292d,
  0x2d,
  0x0,
  0x0,
  0x2d,
  0x2d,
  0x0,
  0x0,
  0x0,
  0x2d,
  0x0,
  0x0,
  0x5d002d,
  0x2d4125,
  0x0,
  0xa5999a25413e000000a59925413d005d0000000000005d2925413e000000005d29413d2d,
  0x2d,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_523 : Complete ledger (pack8_523.zip asks8_523) :=
    (severalTenRequests k8_523_0
    (endOf ledger))
end DFlat.Cartwheel

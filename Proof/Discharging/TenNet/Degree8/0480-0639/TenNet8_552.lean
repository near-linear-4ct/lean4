import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_17

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_552_0 : manyTenRequests ledger ((pack8_552.zip asks8_552).drop 0) [
  0x0,
  0x0,
  0x290051250000005125000000290051258539,
  0x41000000852539,
  0x0,
  0x290000008d0000005d290000298d254100000000a69942852500a59900a599850000005d9a000000a5999a5d29a8852541393e0000008d2500a59900008500a95d29a78d254100000051250000a599250000a9255d294100000029005125000029a599a8254185393d,
  0x29005125,
  0x0,
  0x0,
  0x29,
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
  0x0] = true := by decide +kernel

theorem verified8_552 : Complete ledger (pack8_552.zip asks8_552) :=
    (severalTenRequests k8_552_0
    (endOf ledger))
end DFlat.Cartwheel

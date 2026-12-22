import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_20

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_671_0 : manyTenRequests ledger ((pack8_671.zip asks8_671).drop 0) [
  0x0,
  0x3500813900000079350000790000a6417935a5813925,
  0x3d000000a5393d4125,
  0x0,
  0xa699393d4100003d00003da839412500000000a699393d410000aa393d000000a78d3a3da83941257900000000a58d393d410000aa393d000000a78d3a3da83941250000000000a6998d393e00a699a9393d41000000ab8d3e3900aa393d00000000ac8d3a9a3e00000082a78d3a3da83941257935,
  0x8239253a7935,
  0x0,
  0x0,
  0x354125,
  0x398d25,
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
  0x85399a25413e000000a59925413d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_671 : Complete ledger (pack8_671.zip asks8_671) :=
    (severalTenRequests k8_671_0
    (endOf ledger))
end DFlat.Cartwheel

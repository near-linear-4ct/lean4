import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_24

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_796_0 : manyTenRequests ledger ((pack8_796.zip asks8_796).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x410000005100293d39,
  0x0,
  0xa58d393d00000000a58d393d5d4100000000a6993d3941000000a58d393d000000a6993d0000ab8d3e00aa8ea58da6993d392a415d25000041000000ad39414225510000000000a899428d3e39000000a9998ea58d393d0000a6993e000000a7258d3aa6993d00000000512500005dab258d3e0000aa8eac5125a58da6993d394129,
  0x2500510029,
  0x0,
  0x0,
  0x25002941,
  0x510029,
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
  0x8539,
  0x0,
  0x293e8539000029000025002900a5998d000000512500290000250029a59985393e4100008d000029008da59941000029000029a5994100005100290000510029a5994185393d,
  0x39,
  0x0,
  0x0,
  0x2941,
  0x0] = true := by decide +kernel

theorem verified8_796 : Complete ledger (pack8_796.zip asks8_796) :=
    (severalTenRequests k8_796_0
    (endOf ledger))
end DFlat.Cartwheel

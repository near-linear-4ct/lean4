import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_28

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_897_0 : manyTenRequests ledger ((pack8_897.zip asks8_897).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x3d000000513925,
  0x0,
  0x518d3e3900000000518ea58d393d00000000a99aa6998d393e00a699000000007935a6998ea58d393d4100000000aa8d423e39000000000079358ea58d393d000000a6993d0000a88d3e00a58da6993d393500000000a6993d393e0000a6993d0000a88d3eac3d393579410000ab3d39000000aa8d3e3900ab393d0000a6993e0000a78d3aa6993dad3941425125,
  0x51390000000000007935393a5125,
  0x0,
  0x0,
  0x5125,
  0x5125,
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
  0x5125,
  0x0,
  0x41000000425125000025850000003d4100003d0000003d42512535,
  0x35,
  0x0,
  0x0,
  0x2500910035,
  0x81,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_897 : Complete ledger (pack8_897.zip asks8_897) :=
    (severalTenRequests k8_897_0
    (endOf ledger))
end DFlat.Cartwheel

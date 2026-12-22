import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_29

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_941_0 : manyTenRequests ledger ((pack8_941.zip asks8_941).drop 0) [
  0x25,
  0x29253e0081390000002925000000a58d292500a58d81393d00000000a58d393d000000ad8d3e39000000a8998ea58d393d2925000000aa393d000000ad8d3e3900000000828d3aaa393d292579350000000081393e00000081a699393d000000a58d393d00000000a6998d393e00a699aa393d793500000000a98d3900a699ab393d29000000a6993d390000a699a98d3900a699ab393d29793e000000a6993d390000a69900a699a98d393e0000a78d3aa699ab393d290000a6993d0000a98d3eaa3d390000a69900ac9aa699a98d393e0000a78d3aa699aa393d2979352541,
  0x3500003500000000000082393a79352925,
  0x2535,
  0x0,
  0x29250000000079352541,
  0x398d2925,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x29253d000000a5993e250000a599253d41,
  0x0,
  0x0,
  0x0,
  0x392541,
  0x39,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_941 : Complete ledger (pack8_941.zip asks8_941) :=
    (severalTenRequests k8_941_0
    (endOf ledger))
end DFlat.Cartwheel

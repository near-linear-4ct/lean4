import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_25

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_805_0 : manyTenRequests ledger ((pack8_805.zip asks8_805).drop 0) [
  0x0,
  0x0,
  0x35,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x410000003500813d39,
  0x0,
  0xa58d393d000000a6993d00a699000081a6993d393e41000000a58d393d000000a6993d000000818da69900a58d00a58d81a6993d393e41790000000000a899428d3e39000000a9998ea58d393d0000a6993e000000a7258d3aa6993d0000a69900ab9aa6998d3e00000029aa258ea58da6993d3941000000000000a89942828d3e3900000000828d3aac393d0000a6993e00000000a725828d3aa6993d00000000829aa69900ab9a00ab9a82a6998d3eac3d39417935,
  0x82393a7935,
  0x0,
  0x0,
  0x793541,
  0x7935,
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
  0xa5993e410000a599413d,
  0x0] = true := by decide +kernel

theorem verified8_805 : Complete ledger (pack8_805.zip asks8_805) :=
    (severalTenRequests k8_805_0
    (endOf ledger))
end DFlat.Cartwheel

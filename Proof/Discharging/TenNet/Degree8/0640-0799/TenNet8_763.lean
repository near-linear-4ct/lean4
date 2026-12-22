import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_23

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_763_0 : manyTenRequests ledger ((pack8_763.zip asks8_763).drop 0) [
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
  0xa68d393d000000a7993d00a799000081a7993d393e41000000a68d393d000000a7993d000000818da79900a68d00a68d81a7993d393e41790000000000a999428d3e39000000aa998ea68d393d0000a7993e000000a8258d3aa7993d0000a79900ac9aa7998d3e0000a581ab258ea68da7993d3941000000000000a99942828d3e3900000000828d3aad393d0000a7993e00000000a825828d3aa7993d00000000829aa799000082ac9aa7998d3ead3d39417935,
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
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_763 : Complete ledger (pack8_763.zip asks8_763) :=
    (severalTenRequests k8_763_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_38

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1247_0 : manyTenRequests ledger ((pack8_1247.zip asks8_1247).drop 0) [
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
  0x3d0000000000a6993d413e6d000000a7813d367539000000a6993d41000000ac8d413ea93d000000ac8d413ea93d6d39000000a6993d410000a88d3ea93d3975350000003d000000a699413e0000a69941ab813d3900003d0000ac8d3ea93d390000a6993e0000aa8d3aa6993d0000a581a699ac8d3ea93d3941353600000000a699413d000000a699413e00ab813d00000000a69981413e0000a69941ab813d7639000000aa8d3a3d0000a6993e0000aa8d3aa6993d410000ac8d3ea581a93d0000a699ac8da93d3ea581413935366d31,
  0x75353900000000a58139356d31,
  0x0,
  0x0,
  0x764135366d31,
  0x8d3931,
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
  0xa599413e0000a599413d,
  0x0,
  0x0,
  0x0,
  0x6d31,
  0x39] = true := by decide +kernel

theorem verified8_1247 : Complete ledger (pack8_1247.zip asks8_1247) :=
    (severalTenRequests k8_1247_0
    (endOf ledger))
end DFlat.Cartwheel

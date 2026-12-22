import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_27

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_866_0 : manyTenRequests ledger ((pack8_866.zip asks8_866).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x25,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x3d4100003500000035513925,
  0x0,
  0xaa35393d00000000ad8d3e35390000aa35393d51000000a79900a799ad8d35390000a799350000ac8136a799aa35393d3e410000003d000000ad8d3e3500a68daa353d3900003d0000a98d3e00ac81a7993d390000a7993e0000a88d3aa7993d0000a581a799ad8d3eaa3d393541360000ab3d3900000000ad8d3e353900ab393d00000000a7993e35000000a88d3aa799353dae393641425125,
  0xa581353900000000a58139355125,
  0x0,
  0x0,
  0x425125,
  0x258d39,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_866 : Complete ledger (pack8_866.zip asks8_866) :=
    (severalTenRequests k8_866_0
    (endOf ledger))
end DFlat.Cartwheel

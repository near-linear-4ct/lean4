import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_36

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1179_0 : manyTenRequests ledger ((pack8_1179.zip asks8_1179).drop 0) [
  0x3d00003d00a69900a6993d39413e0000007539000000a6993d41000000ad8d413eaa3d0000a98d3eaa3d753935000000a699413d00000000a7818da699413e0000a69941ac813d39000000ab8d3a3d0000a581ad8d3eaa3d390000a6993e0000ab8d3aa6993d00a58100a581a699ad8d3eaa3d3941353100000000a699413d0000a8813d7539000000a6993d41000000ad8d413eaa3d0000a98d3eaa3d753935000000a699413d000000a699413e00ac813d00000000a69981413e0000a69941ac813d7639000000ab8d3a3d0000a6993e0000ab8d3aa6993d410000ad8d3ea581aa3d0000a699ad8daa3d3ea581413935316d36,
  0x6d31813a3500000000006d3181360000006d82a5813539,
  0x0,
  0x0,
  0x6d31350000006d310000a5990000766d31354136,
  0x8235368d39,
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
  0x350000358141,
  0x39,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1179 : Complete ledger (pack8_1179.zip asks8_1179) :=
    (severalTenRequests k8_1179_0
    (endOf ledger))
end DFlat.Cartwheel

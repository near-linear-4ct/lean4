import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_9

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_312_0 : manyTenRequests ledger ((pack8_312.zip asks8_312).drop 0) [
  0x0,
  0x85422500a525410000000085a799422500a799a525413d0000a7993d0000a626a7993d410000a93e4200a799a8423da54125aa8539,
  0xa5413a85250000a541250000003ea541258539,
  0x3925,
  0x0,
  0xa52541000000a525413e0000008e0000008e9aa525413e853900008d00008da525410000a699a52541a785393d,
  0x853925,
  0x0,
  0x0,
  0x41,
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
  0xa6993d410000a6993da54125,
  0x0,
  0x0,
  0x0,
  0xa525413e0000a525413d,
  0x0,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_312 : Complete ledger (pack8_312.zip asks8_312) :=
    (severalTenRequests k8_312_0
    (endOf ledger))
end DFlat.Cartwheel

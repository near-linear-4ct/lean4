import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_2

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_74_0 : manyTenRequests ledger ((pack8_74.zip asks8_74).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa83da74100a942a741a83d2500a626a741a83da52529,
  0xa52925,
  0x0,
  0x0,
  0xa629a99925420000a7999aa525413ea83d,
  0x0,
  0x0,
  0x0,
  0x91422500a6913d00003da52541,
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
  0xa5,
  0x42a93d99ae410000ad3eae419da93d3a00ae41a93d0000003eae419da93d99a72600004100ae41ad3e9da726a93d3a29000099aaae4142a82aa93da529250000ac429dab3eae41a93d0000ac429dab3eae41a635a726a93d2900ab3eaa42a82aae41a93da5292539,
  0xa93a3d290000a93a3da5292500a63d00a726a63d2900a82aa63da5292539,
  0xa525290000a63da82a2500a63da726a5252939,
  0xa5] = true := by decide +kernel

theorem verified8_74 : Complete ledger (pack8_74.zip asks8_74) :=
    (severalTenRequests k8_74_0
    (endOf ledger))
end DFlat.Cartwheel

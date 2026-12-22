import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_27

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_886_0 : manyTenRequests ledger ((pack8_886.zip asks8_886).drop 0) [
  0x51390000000000a53d8d393a5125,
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
  0x41000000415125,
  0x0,
  0x513e000000008539513d000000000085399aa5993e0000008539a5993d41000000a799420000000085399aa599413e000000853900003100003975a599413d0000000085393d0000a7990000000085399aa599413e00a69900003100003975a599413d425125,
  0x5125,
  0x0,
  0x0,
  0x9100750000000042512535,
  0x3500750039,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_886 : Complete ledger (pack8_886.zip asks8_886) :=
    (severalTenRequests k8_886_0
    (endOf ledger))
end DFlat.Cartwheel

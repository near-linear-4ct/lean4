import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_27

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_882_0 : manyTenRequests ledger ((pack8_882.zip asks8_882).drop 0) [
  0x0,
  0x3100000041000051253539,
  0x31,
  0x51313d0000a6993e0000005131a6993d41000000000000a88d399a31a699413e000000a7994231000000a5693531a699413d00000000000000a88d399a31a699413e00a799000000a5693531a699413d425125,
  0x25,
  0x0,
  0x0,
  0x9941000000913d00000000913d425125,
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
  0x25,
  0x0,
  0xa5993d41000000a599413e0000a599413d00000000a599413e0000a599413d425125,
  0x0,
  0x0,
  0x0,
  0x4100003d0000003d425125,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_882 : Complete ledger (pack8_882.zip asks8_882) :=
    (severalTenRequests k8_882_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_25

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_824_0 : manyTenRequests ledger ((pack8_824.zip asks8_824).drop 0) [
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
  0x5125,
  0x0,
  0x313d0000000075313e000031a5993d41000000a5990000a5997531413e000031000031a599413d00000000a5990000a5997531413e00a699000031a599413d425125,
  0x25,
  0x0,
  0x0,
  0x31410000007531000000007531425125,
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
  0x3d000000313e00a5993d4100000000007531413e0000a599413d0000000000007531413e0000a599413d425125] = true := by decide +kernel

theorem verified8_824 : Complete ledger (pack8_824.zip asks8_824) :=
    (severalTenRequests k8_824_0
    (endOf ledger))
end DFlat.Cartwheel

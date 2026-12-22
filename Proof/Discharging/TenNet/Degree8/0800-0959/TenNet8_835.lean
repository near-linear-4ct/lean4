import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_26

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_835_0 : manyTenRequests ledger ((pack8_835.zip asks8_835).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x3d410000410000415125,
  0x0,
  0x8539513e00000085390000008539513d000000000085399aa5993e000000750000318539a5993d41000000a7994200000085390000007500008e85399aa599413e0000007500003185390000008531000000853975a599413d0000000085393d0000a79900000085390000007500008e85399aa599413e0000008539a6990000008531000000853975a599413d425125,
  0x51000000755125,
  0x0,
  0x0,
  0x250091000025750000410000310000003142512535,
  0x35000031750039,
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
  0x25,
  0x0,
  0xa5993d41000000a599413e0000a599413d00000000a599413e0000a599413d425125,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_835 : Complete ledger (pack8_835.zip asks8_835) :=
    (severalTenRequests k8_835_0
    (endOf ledger))
end DFlat.Cartwheel

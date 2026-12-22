import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_24

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_774_0 : manyTenRequests ledger ((pack8_774.zip asks8_774).drop 0) [
  0x0,
  0x990000000000992542913d0000000000005d293e2591000000005d2925000029000051000051a65d2925913da59941,
  0x0,
  0x0,
  0x0,
  0x5d292541,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x3d41,
  0x0,
  0x29a82599423e00000000005d29250000005d2900000000612a5d00000000612a5d510000005551aa5d29259aa5993e4100000000005d29422500a68da742990000005d29000051000051aa5d2925a99aa599413d,
  0x0,
  0x0,
  0x0,
  0x990000000000992542913d0000000000005d293e2591000000005d2925000029000051000051a65d2925913da59941,
  0x0,
  0x0,
  0x0,
  0x5d292541,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x8d39] = true := by decide +kernel

theorem verified8_774 : Complete ledger (pack8_774.zip asks8_774) :=
    (severalTenRequests k8_774_0
    (endOf ledger))
end DFlat.Cartwheel

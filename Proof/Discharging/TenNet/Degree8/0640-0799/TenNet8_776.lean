import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_24

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_776_0 : manyTenRequests ledger ((pack8_776.zip asks8_776).drop 0) [
  0x0,
  0x3d00003d9100000029000051000051a65d29253d0000990000290000005d29a599253d9141,
  0x41009d003d,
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
  0x3d41,
  0x0,
  0x29a82599423e00000000005d29250000005d2900000000612a5d00000000612a5d510000005551aa5d29259aa5993e4100000000005d29422500a68da742990000005d29000051000051aa5d2925a99aa599413d,
  0x0,
  0x0,
  0x0,
  0x913d00009100000000005d2925913da59941,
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
  0x41] = true := by decide +kernel

theorem verified8_776 : Complete ledger (pack8_776.zip asks8_776) :=
    (severalTenRequests k8_776_0
    (endOf ledger))
end DFlat.Cartwheel

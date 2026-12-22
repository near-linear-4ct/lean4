import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_29

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_931_0 : manyTenRequests ledger ((pack8_931.zip asks8_931).drop 0) [
  0x29250000000000853929253d00000000a6299aa5993e2500a5990000008529a599253d41,
  0x0,
  0x0,
  0x0,
  0x39000000392541,
  0x250039,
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
  0x3d41,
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
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_931 : Complete ledger (pack8_931.zip asks8_931) :=
    (severalTenRequests k8_931_0
    (endOf ledger))
end DFlat.Cartwheel

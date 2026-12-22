import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_29

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_939_0 : manyTenRequests ledger ((pack8_939.zip asks8_939).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x29253d000000a5993e250000a599253d41,
  0x0,
  0x0,
  0x0,
  0x2925000000003d00003d91292541,
  0x810039,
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
  0x0] = true := by decide +kernel

theorem verified8_939 : Complete ledger (pack8_939.zip asks8_939) :=
    (severalTenRequests k8_939_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_29

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_929_0 : manyTenRequests ledger ((pack8_929.zip asks8_929).drop 0) [
  0x41,
  0x41,
  0x0,
  0x0,
  0x0,
  0x3d000000a5993e250000a599253d41,
  0x0,
  0x0,
  0x0,
  0x2541,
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
  0x3d41,
  0x0,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_929 : Complete ledger (pack8_929.zip asks8_929) :=
    (severalTenRequests k8_929_0
    (endOf ledger))
end DFlat.Cartwheel

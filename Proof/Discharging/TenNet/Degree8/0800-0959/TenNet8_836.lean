import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_26

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_836_0 : manyTenRequests ledger ((pack8_836.zip asks8_836).drop 0) [
  0x0,
  0x425125,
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
  0x3d4100003d0000003d425125,
  0x0,
  0x0,
  0x0,
  0x425125,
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

theorem verified8_836 : Complete ledger (pack8_836.zip asks8_836) :=
    (severalTenRequests k8_836_0
    (endOf ledger))
end DFlat.Cartwheel

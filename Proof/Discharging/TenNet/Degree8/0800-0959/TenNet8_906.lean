import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_28

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_906_0 : manyTenRequests ledger ((pack8_906.zip asks8_906).drop 0) [
  0x4100000000a5993536410000000000a599353641425125,
  0x2500002500000051258d39,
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
  0x0,
  0x0,
  0x3d4100003d0000003d425125,
  0x0,
  0x0,
  0x0,
  0x425125,
  0x39,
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

theorem verified8_906 : Complete ledger (pack8_906.zip asks8_906) :=
    (severalTenRequests k8_906_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_31

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_997_0 : manyTenRequests ledger ((pack8_997.zip asks8_997).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x3d,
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
  0x0,
  0x0,
  0x693100994100000000693141000000006100693141913d00003d0000009941000000009941913d31000000913d00000091009941000000694100000069a59941913d31612d,
  0x2d,
  0x0,
  0x0,
  0x612d,
  0x41,
  0x0,
  0x0,
  0x2d,
  0x41] = true := by decide +kernel

theorem verified8_997 : Complete ledger (pack8_997.zip asks8_997) :=
    (severalTenRequests k8_997_0
    (endOf ledger))
end DFlat.Cartwheel

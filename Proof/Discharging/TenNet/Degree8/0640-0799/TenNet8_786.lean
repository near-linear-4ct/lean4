import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_24

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_786_0 : manyTenRequests ledger ((pack8_786.zip asks8_786).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x61a5993e4100002d000061a599413d,
  0x0,
  0x0,
  0x0,
  0x3d000000913da59941,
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
  0x6141,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_786 : Complete ledger (pack8_786.zip asks8_786) :=
    (severalTenRequests k8_786_0
    (endOf ledger))
end DFlat.Cartwheel

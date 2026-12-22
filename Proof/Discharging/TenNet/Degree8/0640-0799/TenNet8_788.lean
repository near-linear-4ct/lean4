import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_24

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_788_0 : manyTenRequests ledger ((pack8_788.zip asks8_788).drop 0) [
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
  0x3d009941,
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
  0xa5993e410000a599413d,
  0x0,
  0x0,
  0x0,
  0x3d009941,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_788 : Complete ledger (pack8_788.zip asks8_788) :=
    (severalTenRequests k8_788_0
    (endOf ledger))
end DFlat.Cartwheel

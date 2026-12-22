import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_21

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_694_0 : manyTenRequests ledger ((pack8_694.zip asks8_694).drop 0) [
  0x0,
  0x0,
  0x813541,
  0x41,
  0x0,
  0x0,
  0x3541,
  0x41,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa88d259aa5993e410000a6429900a79aa599413d,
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
  0x0] = true := by decide +kernel

theorem verified8_694 : Complete ledger (pack8_694.zip asks8_694) :=
    (severalTenRequests k8_694_0
    (endOf ledger))
end DFlat.Cartwheel

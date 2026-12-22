import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_26

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_854_0 : manyTenRequests ledger ((pack8_854.zip asks8_854).drop 0) [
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
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x5125,
  0x25,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_854 : Complete ledger (pack8_854.zip asks8_854) :=
    (severalTenRequests k8_854_0
    (endOf ledger))
end DFlat.Cartwheel

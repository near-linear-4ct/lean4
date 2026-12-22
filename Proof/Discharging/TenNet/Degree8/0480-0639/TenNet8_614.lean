import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_19

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_614_0 : manyTenRequests ledger ((pack8_614.zip asks8_614).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x852541393e00000085393d,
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

theorem verified8_614 : Complete ledger (pack8_614.zip asks8_614) :=
    (severalTenRequests k8_614_0
    (endOf ledger))
end DFlat.Cartwheel

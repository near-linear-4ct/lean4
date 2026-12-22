import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_23

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_752_0 : manyTenRequests ledger ((pack8_752.zip asks8_752).drop 0) [
  0x85399aa5993e410000008539000085a599413d,
  0x0,
  0x0,
  0x0,
  0x39,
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

theorem verified8_752 : Complete ledger (pack8_752.zip asks8_752) :=
    (severalTenRequests k8_752_0
    (endOf ledger))
end DFlat.Cartwheel

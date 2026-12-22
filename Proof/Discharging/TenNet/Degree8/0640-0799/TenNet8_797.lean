import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_24

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_797_0 : manyTenRequests ledger ((pack8_797.zip asks8_797).drop 0) [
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
  0x2500293e410000a599413d,
  0x0,
  0x0,
  0x0,
  0x2941,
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
  0x293e410000a599413d,
  0x0] = true := by decide +kernel

theorem verified8_797 : Complete ledger (pack8_797.zip asks8_797) :=
    (severalTenRequests k8_797_0
    (endOf ledger))
end DFlat.Cartwheel

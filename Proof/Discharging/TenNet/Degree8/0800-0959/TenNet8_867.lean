import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_27

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_867_0 : manyTenRequests ledger ((pack8_867.zip asks8_867).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x41000000425125,
  0x0,
  0x0,
  0x0,
  0x5125,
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
  0x0] = true := by decide +kernel

theorem verified8_867 : Complete ledger (pack8_867.zip asks8_867) :=
    (severalTenRequests k8_867_0
    (endOf ledger))
end DFlat.Cartwheel

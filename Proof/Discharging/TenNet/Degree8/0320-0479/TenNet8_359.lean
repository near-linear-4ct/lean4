import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_11

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_359_0 : manyTenRequests ledger ((pack8_359.zip asks8_359).drop 0) [
  0xa629a541253539,
  0x3525,
  0x0,
  0xa525413e0000a699a525413d,
  0x0,
  0x0,
  0x0,
  0xa52541,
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
  0xa54125,
  0x0,
  0x0,
  0x0,
  0x3d,
  0x0,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_359 : Complete ledger (pack8_359.zip asks8_359) :=
    (severalTenRequests k8_359_0
    (endOf ledger))
end DFlat.Cartwheel

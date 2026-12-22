import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_7

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_255_0 : manyTenRequests ledger ((pack8_255.zip asks8_255).drop 0) [
  0x8525000000a541258539,
  0x25,
  0x0,
  0xa52541000000a525413e000000a525413e85390000a525410000a52541a685393d,
  0x3925,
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
  0xa54125,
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
  0x0] = true := by decide +kernel

theorem verified8_255 : Complete ledger (pack8_255.zip asks8_255) :=
    (severalTenRequests k8_255_0
    (endOf ledger))
end DFlat.Cartwheel

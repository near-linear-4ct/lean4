import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_10

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_341_0 : manyTenRequests ledger ((pack8_341.zip asks8_341).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x410000a525413d0000a54125a68539,
  0x8539,
  0x0,
  0x0,
  0x4100000000a525413e85390000a5254100a685393d,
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

theorem verified8_341 : Complete ledger (pack8_341.zip asks8_341) :=
    (severalTenRequests k8_341_0
    (endOf ledger))
end DFlat.Cartwheel

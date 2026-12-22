import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_11

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_367_0 : manyTenRequests ledger ((pack8_367.zip asks8_367).drop 0) [
  0x8d25,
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
  0x0] = true := by decide +kernel

theorem verified8_367 : Complete ledger (pack8_367.zip asks8_367) :=
    (severalTenRequests k8_367_0
    (endOf ledger))
end DFlat.Cartwheel

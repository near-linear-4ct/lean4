import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_6

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_222_0 : manyTenRequests ledger ((pack7_222.zip asks7_222).drop 0) [
  0xa921853a000000ab31792100ac79000000b07571ad7a31ac792186a68539360000a5317900a779a83a850000a5317900000000af2dae316d757121aa86a6853935,
  0xa52d3175716d,
  0x0,
  0x0,
  0x7d000000797d3500007da585000000007e793200a58531000000a77a31008621a58500a621a585797d3539,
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
  0xa8792186a58539360000a63a8500a786a5853935,
  0x0,
  0x0,
  0x0,
  0x7d3500008500003100008500a585797d3539,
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

theorem verified7_222 : Complete ledger (pack7_222.zip asks7_222) :=
    (severalTenRequests k7_222_0
    (endOf ledger))
end DFlat.Cartwheel

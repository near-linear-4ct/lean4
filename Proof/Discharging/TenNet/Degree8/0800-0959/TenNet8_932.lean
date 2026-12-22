import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_29

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_932_0 : manyTenRequests ledger ((pack8_932.zip asks8_932).drop 0) [
  0x0,
  0x0,
  0x41,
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
  0xa58d393d00000000aa8d423e39000000a8998ea58d393d2925000000a58d393d000000a6993d390000a69900a699a98d393e0000a78d3aa699ab393d292541,
  0x2925,
  0x0,
  0x0,
  0x41] = true := by decide +kernel

theorem verified8_932 : Complete ledger (pack8_932.zip asks8_932) :=
    (severalTenRequests k8_932_0
    (endOf ledger))
end DFlat.Cartwheel

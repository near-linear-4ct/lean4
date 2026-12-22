import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_29

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_933_0 : manyTenRequests ledger ((pack8_933.zip asks8_933).drop 0) [
  0x25,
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
  0x3900000085393d0000000000a59985393e25000039000039a599253d41,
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
  0x3d41,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_933 : Complete ledger (pack8_933.zip asks8_933) :=
    (severalTenRequests k8_933_0
    (endOf ledger))
end DFlat.Cartwheel

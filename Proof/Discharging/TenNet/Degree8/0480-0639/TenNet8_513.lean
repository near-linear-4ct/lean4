import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_16

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_513_0 : manyTenRequests ledger ((pack8_513.zip asks8_513).drop 0) [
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
  0xa551a6999a25413e0000a69900a551a69925413d,
  0x0,
  0x0,
  0x0,
  0x913d,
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
  0xa551413925,
  0x0,
  0xa79942250000a6992600000000003d3e8d91a839a551a6992541,
  0x3d00009d00009900009d913d412600009d00009900009d913d000000008d3e91a551000000008d3e91a5519d0000a7398d0000a7398da69d99a8913d4125,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_513 : Complete ledger (pack8_513.zip asks8_513) :=
    (severalTenRequests k8_513_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_40

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1282_0 : manyTenRequests ledger ((pack8_1282.zip asks8_1282).drop 0) [
  0x692d,
  0x5d290000009d410000006952a55100a5515d29250000000000009d41512a2500000000009d4151260000009d52a5512529000000000000009d415e512a250000000000009d415e5126000000410000419d52a5512529692d,
  0x692d,
  0x2d,
  0x9d41,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0x5d29000039000039a55100a5515d2925000000a551252900000000a55125298539000000a5512529000000a5512529000000a55125298539692d,
  0x5d292500000039692d,
  0x2d,
  0x2d009d0000009d413d,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0x692d,
  0x0,
  0x0,
  0x2d,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0x41] = true := by decide +kernel

theorem verified8_1282 : Complete ledger (pack8_1282.zip asks8_1282) :=
    (severalTenRequests k8_1282_0
    (endOf ledger))
end DFlat.Cartwheel

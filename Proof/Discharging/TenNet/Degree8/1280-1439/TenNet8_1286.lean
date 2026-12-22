import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_40

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1286_0 : manyTenRequests ledger ((pack8_1286.zip asks8_1286).drop 0) [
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
  0xa5512925000000000000ab463d41a8455126290000000000aa463d41a745512a00000000418d0000a9818ea68d3d52a5512925393a,
  0xa5512925393a,
  0x0,
  0x9d4151262900000000009d41512a0000009d52a5512925,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x8539,
  0x0,
  0x0,
  0x3d,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1286 : Complete ledger (pack8_1286.zip asks8_1286) :=
    (severalTenRequests k8_1286_0
    (endOf ledger))
end DFlat.Cartwheel

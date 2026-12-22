import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_15

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_492_0 : manyTenRequests ledger ((pack8_492.zip asks8_492).drop 0) [
  0x0,
  0x3d41252a0000003d2529,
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
  0xa5519a523e412500000000a6995241253d2a0000000000a5519a25413e00a7253d29,
  0x0,
  0x0,
  0x0,
  0x3d41252a0000003d2529,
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

theorem verified8_492 : Complete ledger (pack8_492.zip asks8_492) :=
    (severalTenRequests k8_492_0
    (endOf ledger))
end DFlat.Cartwheel

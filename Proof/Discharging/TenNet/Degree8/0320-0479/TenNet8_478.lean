import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_14

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_478_0 : manyTenRequests ledger ((pack8_478.zip asks8_478).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa5512a250000a5512529,
  0x2925,
  0x0,
  0xa699a5519a523e41250000a6994100a5510000a551a6995241253d2a000000a5512500a6990000a699a5519a25413e00a841a7253d29,
  0x0,
  0x0,
  0x0,
  0x913d41252a00000000913d2529,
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
  0x29,
  0x25,
  0x0,
  0xa699a5519a523e412500000000a551a6995241253d2a0000000000a699a5519a25413e00a841a7253d29,
  0x0] = true := by decide +kernel

theorem verified8_478 : Complete ledger (pack8_478.zip asks8_478) :=
    (severalTenRequests k8_478_0
    (endOf ledger))
end DFlat.Cartwheel

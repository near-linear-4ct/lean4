import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_24

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_785_0 : manyTenRequests ledger ((pack8_785.zip asks8_785).drop 0) [
  0x0,
  0x413d00003d00003d8539,
  0x0,
  0x612d00000000612d3e0000008e0000008e612d3e853900002d000000392d610000002d61a59900a89aa5998d00002d00000000005d259a2d61a599000000008e9a2d0000008e9a00000000005d258e9a2d61a59985393e41000000612d00002d8d00002d000000852d610000002d618da59941000061000000a64299612d00002d00000025005d2d61a59941000000618e00008e000000a642998e612d0000000029252d000000000029255d2e000025005da79a2d61a5994185393d,
  0x2d0000002d8539,
  0x0,
  0x0,
  0x2d00002d000000912d6141,
  0x9d003d,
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
  0x41,
  0x0,
  0x2d000000002d61a5993e41000000612d0000002d61a599413d,
  0x0,
  0x0,
  0x0,
  0x3d000000913da59941,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_785 : Complete ledger (pack8_785.zip asks8_785) :=
    (severalTenRequests k8_785_0
    (endOf ledger))
end DFlat.Cartwheel

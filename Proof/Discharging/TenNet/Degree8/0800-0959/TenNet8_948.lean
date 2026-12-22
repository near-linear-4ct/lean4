import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_29

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_948_0 : manyTenRequests ledger ((pack8_948.zip asks8_948).drop 0) [
  0x0,
  0xa7992542312d0000a699250000a6993100a6990000a85129a55da69931252d41,
  0x8d2d00000000a55d312d8d39,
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
  0x85392d00008d00000000859a2da69900a6998d4100000000a82599422d0000000000a82599428e2d850000000000003531ab8d259a2da6990000008e2d00000000a55d31252d0000acab8d252d8e9aa6998541393e000000852d008d000000000000a55d31253a852d0000aa252d8da69941000000a742992d000000a55d00a55d35312da6994100008e0000a742990000a742998e2d000000a99a312e00a99a00008ea55da99a312da6994185393d,
  0x8539,
  0x0,
  0x0,
  0x3d00003d912d41,
  0x3d,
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
  0xa88d31259a2da699413e000000a742992d000000a55d312da699413d] = true := by decide +kernel

theorem verified8_948 : Complete ledger (pack8_948.zip asks8_948) :=
    (severalTenRequests k8_948_0
    (endOf ledger))
end DFlat.Cartwheel

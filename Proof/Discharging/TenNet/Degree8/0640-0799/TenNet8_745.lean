import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_23

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_745_0 : manyTenRequests ledger ((pack8_745.zip asks8_745).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x3d0000003d8539,
  0x0,
  0x2d0000002d3e00000000692d3e8539000000692d00002da59900a5998d000000692da59900002d00002d000000692d8e9aa59985393e4100002d008d000000692d00002d8da59941000000692d000000692da5994100008e0000008e692d0000690000a69a692da5994185393d,
  0x692d,
  0x0,
  0x0,
  0x692d41,
  0x2d,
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
  0x2da5993e4100002d00002da599413d,
  0x0,
  0x0,
  0x0,
  0x3d009941,
  0x0] = true := by decide +kernel

theorem verified8_745 : Complete ledger (pack8_745.zip asks8_745) :=
    (severalTenRequests k8_745_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_23

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_746_0 : manyTenRequests ledger ((pack8_746.zip asks8_746).drop 0) [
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
  0xa5993e410000a599413d,
  0x0,
  0x0,
  0x0,
  0x3d009941,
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
  0x9991000000a6992542000000990000008135008da6992542913d00000000000069716d2d250000000000000029512a558d00000081350000810039aa358d253e91000000000029512a5500008100a88135000081392500008100a88135000000000029512a558d00000000313681a935a78d25913da59941,
  0x8d000000003d3a8d350000358100008d00008d0000003d009d9100a5918d813539] = true := by decide +kernel

theorem verified8_746 : Complete ledger (pack8_746.zip asks8_746) :=
    (severalTenRequests k8_746_0
    (endOf ledger))
end DFlat.Cartwheel

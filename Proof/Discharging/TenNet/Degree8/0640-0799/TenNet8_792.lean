import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_24

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_792_0 : manyTenRequests ledger ((pack8_792.zip asks8_792).drop 0) [
  0x2d,
  0x2d,
  0x813541006d000031000035000000356d31412d,
  0x9d41006d000031000000319d412d,
  0x2d,
  0x2d,
  0x41006d0000003d412d,
  0x0,
  0x2999423e000000250029a5993e4100005100290000250029a599413d000000a5993e410000a599413d6d0000006d31000000006d9a00000000699a6d31a5993e4100006d000000a642996d3100006d000000696d31a599413d2d,
  0x6d002d,
  0x0,
  0x0,
  0x3d000000913da5994100000099416d0000006d3100003100000031913da599412d,
  0x2d,
  0x0,
  0x0,
  0x6d002d,
  0x2d,
  0x0,
  0x0,
  0x2d,
  0x2d,
  0x0,
  0x0,
  0x6d002d,
  0x0,
  0xa5993e410000a599413d00003d6d0000000031a5993e41000031000031a599413d2d,
  0x2d,
  0x0,
  0x0,
  0x3d009941006d000031000000913da599412d,
  0x2d] = true := by decide +kernel

theorem verified8_792 : Complete ledger (pack8_792.zip asks8_792) :=
    (severalTenRequests k8_792_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_19

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_621_0 : manyTenRequests ledger ((pack8_621.zip asks8_621).drop 0) [
  0x3d0000003d7531,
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
  0x3125,
  0x25,
  0x0,
  0x31000000759a000000a5999a753125413e00000000752541000000a6254175313d,
  0x0,
  0x0,
  0x0,
  0x3d0000003d7531,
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
  0xa739254100000000008d91a59900394125000000a59926410000a699420000008d91a599a7390000a83a3d00aa3d00a93eaa3d8d91a599a7397941253135] = true := by decide +kernel

theorem verified8_621 : Complete ledger (pack8_621.zip asks8_621) :=
    (severalTenRequests k8_621_0
    (endOf ledger))
end DFlat.Cartwheel

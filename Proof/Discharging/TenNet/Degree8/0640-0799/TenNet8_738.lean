import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_23

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_738_0 : manyTenRequests ledger ((pack8_738.zip asks8_738).drop 0) [
  0x0,
  0xa82599423e000000aa8d0000ab8e39aa8d259aa6993e410000a742990000a5398d0000000000ac353989858125a99aa699413d,
  0x0,
  0x0,
  0x0,
  0x3d000000913da59941,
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
  0x0] = true := by decide +kernel

theorem verified8_738 : Complete ledger (pack8_738.zip asks8_738) :=
    (severalTenRequests k8_738_0
    (endOf ledger))
end DFlat.Cartwheel

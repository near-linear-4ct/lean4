import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_20

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_666_0 : manyTenRequests ledger ((pack8_666.zip asks8_666).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0xa5514125,
  0x25,
  0x0,
  0xa6990000aa39a98da6999a25413e000000a742992500a69900a89aa551a69925413d,
  0x0,
  0x0,
  0x0,
  0x91412500000000a535008d2541913d,
  0x390000009d41003d25,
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
  0x39,
  0x39,
  0x0,
  0x3d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_666 : Complete ledger (pack8_666.zip asks8_666) :=
    (severalTenRequests k8_666_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_20

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_667_0 : manyTenRequests ledger ((pack8_667.zip asks8_667).drop 0) [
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
  0x0,
  0xa739254100000000a69939264100a83900008da93da575a739412535,
  0x3d00008d00008da7993d393500003d00009d000099a6913d41000039000000008d39913d000000009d993da539413525,
  0x0] = true := by decide +kernel

theorem verified8_667 : Complete ledger (pack8_667.zip asks8_667) :=
    (severalTenRequests k8_667_0
    (endOf ledger))
end DFlat.Cartwheel

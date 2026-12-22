import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_17

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_570_0 : manyTenRequests ledger ((pack8_570.zip asks8_570).drop 0) [
  0x0,
  0x994100000000993132000000910000a73575000000a73575a551a8993e9131324125000000000000a62d6900a7357531322541000000000000994231322500000000009926313200000000aa6935750000000000a551009976356a2d00a62d6900a969a7357531322541913d,
  0xa55141313225,
  0x0,
  0x0,
  0xa5357531324125,
  0x41,
  0x0,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0xa5510000a66975a55141313225,
  0x4125,
  0x0,
  0xa899422500a699000000ab8da6999a00a55100a551ad69ab8da6999a313225413e0000000000a799423132250000a69900a551a699250000a95126a69900aa9aa551ac69a699253132413d,
  0x0,
  0x0,
  0x0,
  0xa55100993e9131324125000000000000a8697531322541000000000000a62d6900a735a8697531322541913d,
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
  0x0] = true := by decide +kernel

theorem verified8_570 : Complete ledger (pack8_570.zip asks8_570) :=
    (severalTenRequests k8_570_0
    (endOf ledger))
end DFlat.Cartwheel

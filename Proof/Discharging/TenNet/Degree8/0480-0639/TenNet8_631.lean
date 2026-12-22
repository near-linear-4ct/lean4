import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_19

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_631_0 : manyTenRequests ledger ((pack8_631.zip asks8_631).drop 0) [
  0x0,
  0xa899422500a699000000ab8da6999a00a55100a551ad69ab8da6999a313225413e0000000000a799423132250000a69900a551a699250000a95126a69900aa9aa551ac69a699253132413d,
  0x0,
  0x0,
  0x0,
  0x913132412500000000000000a5357531322541913d,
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
  0xa68da5999a313225413e00000000a59900a769a599253132413d,
  0x0,
  0x0,
  0x0,
  0x913d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_631 : Complete ledger (pack8_631.zip asks8_631) :=
    (severalTenRequests k8_631_0
    (endOf ledger))
end DFlat.Cartwheel

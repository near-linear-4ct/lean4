import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_8

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_273_0 : manyTenRequests ledger ((pack8_273.zip asks8_273).drop 0) [
  0xa52541,
  0x2500002641,
  0x0,
  0x0,
  0x410000000031a699422500a699a525413d000000a83e422500a525410000a6994100a742a541253da93539,
  0xa541250000a5412500a7410000008985a629a541253539,
  0x3d000000393525,
  0x0,
  0xa99942250000a7999aa525413e000000a899422500a626a799a525413d,
  0x0,
  0x0,
  0x0,
  0x3d00a52541,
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
  0xa6993d410000a6993da54125,
  0x0,
  0x0,
  0x0,
  0xa525413e0000a525413d,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_273 : Complete ledger (pack8_273.zip asks8_273) :=
    (severalTenRequests k8_273_0
    (endOf ledger))
end DFlat.Cartwheel

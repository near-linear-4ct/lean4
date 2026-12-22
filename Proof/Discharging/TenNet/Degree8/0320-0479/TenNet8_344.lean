import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_10

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_344_0 : manyTenRequests ledger ((pack8_344.zip asks8_344).drop 0) [
  0x0,
  0x0,
  0x9100009100a62900990000a629000039000000398135a6298da8993e914225000000003a0039aa3542250000000099264200a62900000000313681aa35a98d4225913d000000a7263e9100a726000099a726913da52541,
  0x91410000419d0000a726413d00000000393e91009da54100000000a6298d429d000000a629429d91a5413d25,
  0x0,
  0x0,
  0x3500a52541,
  0x2500002641,
  0x0,
  0x0,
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
  0x0] = true := by decide +kernel

theorem verified8_344 : Complete ledger (pack8_344.zip asks8_344) :=
    (severalTenRequests k8_344_0
    (endOf ledger))
end DFlat.Cartwheel

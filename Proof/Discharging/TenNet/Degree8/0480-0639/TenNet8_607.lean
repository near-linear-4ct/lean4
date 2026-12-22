import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_18

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_607_0 : manyTenRequests ledger ((pack8_607.zip asks8_607).drop 0) [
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
  0x993e8d91a9392541000000a69900a851a6993926410000a79942aa39000000998dab3da575a939412535,
  0x913d4126000000993d0000009d410000009d418d000000918da9993d3935000000913d0000008d390000008d399d0000009d99a8913d410000008d3900009900000099a58d39913d00009d000091000091a69d993da739413525,
  0x39,
  0x0,
  0xa57539354125,
  0x41,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x9941a63d813a362500000000ab413d82a58100a93d00ac42a93da84182a5812536390000a73a8100ad4100ad41a73a812500aa41a58100ac42a93da841a581253935,
  0xa58141363d3900000000a581413d39350000390000a63d390000a73a3d00a63d39354125,
  0x35] = true := by decide +kernel

theorem verified8_607 : Complete ledger (pack8_607.zip asks8_607) :=
    (severalTenRequests k8_607_0
    (endOf ledger))
end DFlat.Cartwheel

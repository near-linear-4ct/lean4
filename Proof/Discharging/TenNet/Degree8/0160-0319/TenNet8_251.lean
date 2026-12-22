import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_7

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_251_0 : manyTenRequests ledger ((pack8_251.zip asks8_251).drop 0) [
  0x0,
  0x0,
  0x41,
  0x41,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa999422500a5254100a89900ab3a00a629ab3aa899422500a726a899a525413daa39,
  0xa641260000000000999d42a93d3aa5412500aa3ea841a73d00aa3eab42a73da5412539,
  0x3d390000a5413925,
  0x0,
  0xad8d3a3e422500000000a8994225aa8d3a3d000000ac2542ab8d3ea93d3900000000ad8d3a9a00a626ab8d393e0000a799aa8d3aa9393da52541,
  0xa626410000002641a73d8d39000000a83d8da5413a000000a9423d9d0000a9429da73d8da5413925,
  0x0,
  0x0,
  0xa52541,
  0x390000410000a541398d25,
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
  0x85422500a525410000000085a799422500a799a525413d0000a7993d0000a626a7993d410000a93e4200a799a8423da54125aa8539,
  0xa5413a85250000a541250000003ea541258539] = true := by decide +kernel

theorem verified8_251 : Complete ledger (pack8_251.zip asks8_251) :=
    (severalTenRequests k8_251_0
    (endOf ledger))
end DFlat.Cartwheel

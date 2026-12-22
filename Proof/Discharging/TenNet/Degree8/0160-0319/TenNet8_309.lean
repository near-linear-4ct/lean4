import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_9

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_309_0 : manyTenRequests ledger ((pack8_309.zip asks8_309).drop 0) [
  0x0,
  0xaa993a854225000085a5254100a89900008500a62900ae3a85a899422500a726a899a525413d0000a8993d0000a9993e00a726a8993d410000ac3e4200a629a899ab423da54125ad8539,
  0x8500a5410000000000999d42003da5413a85250000a629a54125000041003e00a74200a6293ea541258539,
  0x39000000853925,
  0x0,
  0x8d42250000008d3ea5254100000000a99942250000a7999aa525413e00000000aa25428e000000a7998e9aa525413e853900000000854225008d000085008da52541000000a899422500a626a799a52541ab85393d,
  0x390000850000a541853925,
  0x0,
  0x0,
  0xa52541,
  0x41003d25,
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
  0xa8993d0000a726a8993d41000000a9993e4200a629a8993da54125,
  0xa54125,
  0x0,
  0x0,
  0xa525413e0000a699a525413d,
  0x0,
  0x0,
  0x0,
  0xa52541,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_309 : Complete ledger (pack8_309.zip asks8_309) :=
    (severalTenRequests k8_309_0
    (endOf ledger))
end DFlat.Cartwheel

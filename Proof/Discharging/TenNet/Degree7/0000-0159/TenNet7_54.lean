import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_1

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_54_0 : manyTenRequests ledger ((pack7_54.zip asks7_54).drop 0) [
  0x39000089a53921,
  0x0,
  0x0,
  0xa52139,
  0x2100002239,
  0x0,
  0x0,
  0x39,
  0x2100002239,
  0x0,
  0x0,
  0xa6222500a525a93a21a739a835,
  0xa935850000aa39ac8536a935890000a9350000a935368985a825a7392200000035000031a935853600ab89a93500ad36a935ab89853aa625a53921,
  0x353900a53921,
  0x0,
  0x390000ac8500ae86ab79ac85213a00ada68586a52139360000a97922aa85a821a73935,
  0xa73922000000000079363a0000853589a625a53921,
  0x0,
  0x0,
  0xa87e793a213500000000a7793a2136a6357d0000000000317e793500a6357da52139,
  0x39000089a53921,
  0x0,
  0x0,
  0xa52139,
  0x2100002239,
  0x0,
  0x0,
  0x39,
  0x2100002239,
  0x0,
  0x0,
  0xa939aa25322200a83500a835a939aa25223100a62500ab35a539a6253200a72da835a539a6253121] = true := by decide +kernel

theorem verified7_54 : Complete ledger (pack7_54.zip asks7_54) :=
    (severalTenRequests k7_54_0
    (endOf ledger))
end DFlat.Cartwheel

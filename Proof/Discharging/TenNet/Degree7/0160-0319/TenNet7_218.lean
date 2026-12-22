import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_6

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_218_0 : manyTenRequests ledger ((pack7_218.zip asks7_218).drop 0) [
  0x3135000000357da63179a5852139,
  0x790000000039897931,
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
  0x7131a68521390000007131000000007a713100007900a821b17131853a000000ac79210000b0217a7131000071007900ad790000b4726dae7aad7921b3713186a6853936000071007900000000b26d21327100aa2179a685390000a73a850000a73a852e0000a73a852d0000ab7aa57921a9860000ab7aa57921a9862e0000ab7aa57921a9862da68539af713135,
  0x710000000000007936a6353a890000a73585a589397131,
  0x0,
  0x0,
  0x313500000079357d39,
  0x890035,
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
  0xa8792186a58539360000a63a8500a786a5853935,
  0x0] = true := by decide +kernel

theorem verified7_218 : Complete ledger (pack7_218.zip asks7_218) :=
    (severalTenRequests k7_218_0
    (endOf ledger))
end DFlat.Cartwheel

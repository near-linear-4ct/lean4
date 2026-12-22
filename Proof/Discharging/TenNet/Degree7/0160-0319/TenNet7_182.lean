import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_5

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_182_0 : manyTenRequests ledger ((pack7_182.zip asks7_182).drop 0) [
  0x0,
  0x4921,
  0x3900003921,
  0x0,
  0x0,
  0x21,
  0x3900003921,
  0x0,
  0x0,
  0x4935390000390000394921,
  0x0,
  0x4936000000a98500a98549363a2100000000b1228649a6853600000000ad7a31ac7986a68500b086a6854936213900000000a7792285490000a8853aae492100aa8600af2249a6850000ab7aa57931aa86ae49a685213935,
  0x39490000003a4921,
  0x0,
  0x0,
  0x357d0000004935000000a72249357d39000000003139350000000085a57939357d0000000000a87e79393500a6357d3a4921,
  0x4900004921,
  0x0,
  0x0,
  0x4921,
  0x3900003921,
  0x0,
  0x0,
  0x21,
  0x3900003921,
  0x0,
  0x0,
  0x3539000000394921,
  0x0,
  0x49363a2100000049a58536000000a87986a58500ab86a585493621390000490000a6853aa949210000aa2249a58500a786a949a585213935,
  0x4900004921,
  0x0] = true := by decide +kernel

theorem verified7_182 : Complete ledger (pack7_182.zip asks7_182) :=
    (severalTenRequests k7_182_0
    (endOf ledger))
end DFlat.Cartwheel

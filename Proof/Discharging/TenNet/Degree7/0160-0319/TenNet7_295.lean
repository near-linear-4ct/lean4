import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_9

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_295_0 : manyTenRequests ledger ((pack7_295.zip asks7_295).drop 0) [
  0x353d0000a6493ea53d392122,
  0x0,
  0x0,
  0x89392122,
  0x0,
  0x0,
  0x39,
  0x0,
  0x0,
  0x39,
  0x0,
  0x0,
  0xa53d392122,
  0x0,
  0x0,
  0x89392122,
  0x0,
  0x0,
  0x39,
  0x0,
  0x0,
  0x39,
  0x0,
  0x0,
  0x79000031003d00000035310000317900003e0000003e7931893900008900000089793100000079313d0000a53d00008535310000a53d3200a53d00a53d3531790000790000a732793e0000a53d3ea6793189392122,
  0x792100000000a53d4921793122,
  0x793122,
  0x3e21228939,
  0x0,
  0x0,
  0x8939,
  0x0] = true := by decide +kernel

theorem verified7_295 : Complete ledger (pack7_295.zip asks7_295) :=
    (severalTenRequests k7_295_0
    (endOf ledger))
end DFlat.Cartwheel

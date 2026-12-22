import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_40

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1306_0 : manyTenRequests ledger ((pack8_1306.zip asks8_1306).drop 0) [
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
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x39000000008d5d3929,
  0x5d3929,
  0x4100000000009d5d264129,
  0x0,
  0x0,
  0x5d264129,
  0x0,
  0x0,
  0x5d29,
  0x0] = true := by decide +kernel

theorem verified8_1306 : Complete ledger (pack8_1306.zip asks8_1306) :=
    (severalTenRequests k8_1306_0
    (endOf ledger))
end DFlat.Cartwheel

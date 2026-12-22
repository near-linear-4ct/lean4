import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_20

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_646_0 : manyTenRequests ledger ((pack8_646.zip asks8_646).drop 0) [
  0x354125,
  0x0,
  0xa5999a3925413e000000a59925413d00850000000000008525413e3900000085393d35,
  0x35,
  0x0,
  0x0,
  0x910035,
  0x81,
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
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_646 : Complete ledger (pack8_646.zip asks8_646) :=
    (severalTenRequests k8_646_0
    (endOf ledger))
end DFlat.Cartwheel

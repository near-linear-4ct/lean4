import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_22

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_706_0 : manyTenRequests ledger ((pack8_706.zip asks8_706).drop 0) [
  0x0,
  0x0,
  0x0,
  0x35000035810000003d00913500009900003d0099358141,
  0x810039,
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
  0xa5993e410000a599413d,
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

theorem verified8_706 : Complete ledger (pack8_706.zip asks8_706) :=
    (severalTenRequests k8_706_0
    (endOf ledger))
end DFlat.Cartwheel

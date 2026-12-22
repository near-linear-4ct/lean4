import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_41

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1312_0 : manyTenRequests ledger ((pack8_1312.zip asks8_1312).drop 0) [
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
  0x3929,
  0x5d264129,
  0x0,
  0x0,
  0x4129,
  0x0,
  0x0,
  0x29,
  0x0,
  0x0,
  0x9d00810000005d2939,
  0x0,
  0x0,
  0x29,
  0x0,
  0x0,
  0x29] = true := by decide +kernel

theorem verified8_1312 : Complete ledger (pack8_1312.zip asks8_1312) :=
    (severalTenRequests k8_1312_0
    (endOf ledger))
end DFlat.Cartwheel

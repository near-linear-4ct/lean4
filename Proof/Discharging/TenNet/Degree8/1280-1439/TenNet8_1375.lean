import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_42

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1375_0 : manyTenRequests ledger ((pack8_1375.zip asks8_1375).drop 0) [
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
  0x0,
  0x0,
  0x2500002551,
  0x0,
  0x350000359d00003d009d75000031007539,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1375 : Complete ledger (pack8_1375.zip asks8_1375) :=
    (severalTenRequests k8_1375_0
    (endOf ledger))
end DFlat.Cartwheel

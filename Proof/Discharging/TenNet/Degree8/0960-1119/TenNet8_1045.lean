import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_32

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1045_0 : manyTenRequests ledger ((pack8_1045.zip asks8_1045).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x85390000000085399aa599413e000000853900003100003175a599413d,
  0x0,
  0x0,
  0x0,
  0x750035,
  0x39,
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
  0x3d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1045 : Complete ledger (pack8_1045.zip asks8_1045) :=
    (severalTenRequests k8_1045_0
    (endOf ledger))
end DFlat.Cartwheel

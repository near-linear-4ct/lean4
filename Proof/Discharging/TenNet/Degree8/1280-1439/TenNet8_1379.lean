import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_43

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1379_0 : manyTenRequests ledger ((pack8_1379.zip asks8_1379).drop 0) [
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
  0x390000396d0000395100009d008100000051253929,
  0x0,
  0x0,
  0x5100002529,
  0x0,
  0x0,
  0x5100002529,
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

theorem verified8_1379 : Complete ledger (pack8_1379.zip asks8_1379) :=
    (severalTenRequests k8_1379_0
    (endOf ledger))
end DFlat.Cartwheel

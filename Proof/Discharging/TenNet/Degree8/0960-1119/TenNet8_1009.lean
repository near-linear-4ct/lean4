import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_31

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1009_0 : manyTenRequests ledger ((pack8_1009.zip asks8_1009).drop 0) [
  0xa5813935,
  0x0,
  0x6d31350000006d310000750000002da59925000000a59925766d31354136,
  0x813500000000006d3135360000000000006d318235368d39,
  0x0,
  0x0,
  0x6d31354136,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x6d9aa599413e0000a6429900006da599413d,
  0x0,
  0x0,
  0x0,
  0x81000000913500000099358141,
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
  0x0] = true := by decide +kernel

theorem verified8_1009 : Complete ledger (pack8_1009.zip asks8_1009) :=
    (severalTenRequests k8_1009_0
    (endOf ledger))
end DFlat.Cartwheel

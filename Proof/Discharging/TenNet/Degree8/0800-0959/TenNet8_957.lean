import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_29

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_957_0 : manyTenRequests ledger ((pack8_957.zip asks8_957).drop 0) [
  0x0,
  0x692d9aa799413e000000692d000000692da799413d0000000000006a2d2e75000000000000a55d29259a2da7992e00000000000000a55d25299a6a2da7992e75413e00000000a842992d000000a669292da799412e0000000000a842996a2d00000000a669296a2da799412e753d31,
  0x31,
  0x0,
  0x0,
  0x913d00000000913d2e000000006a2d00000000006a2d41913d2e7531,
  0x0,
  0x0,
  0x0,
  0x31,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa599413e0000a599413d000000750000a5992e000000006a2da5992e75413e000000a599412e000000006a2d0000006a2da599412e753d31,
  0x0,
  0x0,
  0x0,
  0x913d00000000913d2e000000006a2d00000000006a2d41913d2e7531,
  0x0,
  0x0,
  0x0,
  0x31,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_957 : Complete ledger (pack8_957.zip asks8_957) :=
    (severalTenRequests k8_957_0
    (endOf ledger))
end DFlat.Cartwheel

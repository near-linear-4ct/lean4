import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_40

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1308_0 : manyTenRequests ledger ((pack8_1308.zip asks8_1308).drop 0) [
  0x0,
  0x0,
  0x3500000000795d3529,
  0x3529,
  0x5125000000005125793500000000009d412500000000009d4125793526000000007935000000009d4152000052000000009d4152793525265d29,
  0x5d29,
  0x29,
  0x4129,
  0x0,
  0x0,
  0x29,
  0x0,
  0x0,
  0x29,
  0x0,
  0x0,
  0x9d0039,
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

theorem verified8_1308 : Complete ledger (pack8_1308.zip asks8_1308) :=
    (severalTenRequests k8_1308_0
    (endOf ledger))
end DFlat.Cartwheel

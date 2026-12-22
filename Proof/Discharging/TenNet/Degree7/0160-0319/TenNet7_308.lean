import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_9

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_308_0 : manyTenRequests ledger ((pack7_308.zip asks7_308).drop 0) [
  0x21,
  0x0,
  0x0,
  0x21,
  0x0,
  0x0,
  0x3100000031652d000000652d00003100000031652d4921,
  0x89390000390000008939652d00002d0000002d8939000000652d00002d000000652d89394921,
  0x4921,
  0x21,
  0x3900000039652d000000893900002d0000002d89394921,
  0x21,
  0x0,
  0x4921,
  0x0,
  0x49210000213500002100000049213989000000492131,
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

theorem verified7_308 : Complete ledger (pack7_308.zip asks7_308) :=
    (severalTenRequests k7_308_0
    (endOf ledger))
end DFlat.Cartwheel

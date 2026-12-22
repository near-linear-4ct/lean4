import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_36

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1181_0 : manyTenRequests ledger ((pack8_1181.zip asks8_1181).drop 0) [
  0x0,
  0x0,
  0xa58d393d000000a6993d000000a6998d3e00a58da6993d393541007900007900000075793531,
  0x31,
  0x0,
  0x0,
  0x31,
  0x31,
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
  0x35000039850031,
  0x0,
  0x0,
  0x0,
  0x75,
  0x75,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1181 : Complete ledger (pack8_1181.zip asks8_1181) :=
    (severalTenRequests k8_1181_0
    (endOf ledger))
end DFlat.Cartwheel

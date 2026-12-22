import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_16

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_537_0 : manyTenRequests ledger ((pack8_537.zip asks8_537).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x2925413e00000029413d,
  0x0,
  0x0,
  0x0,
  0x29,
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
  0x5d29,
  0x0,
  0x290051250000005d29000000a69900512a5d00a551a699000000003d8d91a739a699a5515d292541,
  0x5100000000005141265d29000000000000913d2a415d00000000913d4100003d00009d000099a6913d415d29a55125,
  0x39,
  0x0,
  0x29,
  0x41,
  0x0] = true := by decide +kernel

theorem verified8_537 : Complete ledger (pack8_537.zip asks8_537) :=
    (severalTenRequests k8_537_0
    (endOf ledger))
end DFlat.Cartwheel

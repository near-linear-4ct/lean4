import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_17

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_549_0 : manyTenRequests ledger ((pack8_549.zip asks8_549).drop 0) [
  0x35254100000000003541255d29,
  0x269d41,
  0x0,
  0x0,
  0x29,
  0x9d41,
  0x0,
  0x0,
  0x5d2900005d00000000000035853a0000000085353e39415d29a55125,
  0x3d0000002900514125,
  0x0,
  0x290000000051a79942250000005d29a69900005100008d0000a6995da885399a000000a699a885399a000000853900008daaa699a885399a5d2925413e00002900005d00a95d29a55125000051a699000051a699000085a551a6995d2500a69900003900003985a699250000008539a699a9255d29413d,
  0x29005125,
  0x0,
  0x0,
  0x290091000000913d39,
  0x290051258d0039,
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
  0x5d2925413e000000005d29413d,
  0x0] = true := by decide +kernel

theorem verified8_549 : Complete ledger (pack8_549.zip asks8_549) :=
    (severalTenRequests k8_549_0
    (endOf ledger))
end DFlat.Cartwheel

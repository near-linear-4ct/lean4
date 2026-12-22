import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_17

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_544_0 : manyTenRequests ledger ((pack8_544.zip asks8_544).drop 0) [
  0x2500003500000035269d41,
  0x0,
  0x0,
  0x29000000298135,
  0x2500003500000035269d41,
  0x0,
  0x0,
  0x29005125000000290051250000005d2900005d0000a6415d29a551253539,
  0x410000250000000029005125413d39,
  0x35,
  0xa7994225000029a6990000a699000051a6995d9a000000a88d39a6999a00aaa6999a5d2925413e000000005d29a5512500a69900a699000051a6995d2500a69900a551a6992500a699a9255d29413d,
  0x5125,
  0x0,
  0x0,
  0x913d000000003d41250000000000913d41255d29,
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
  0x5125,
  0x25,
  0x0,
  0xa5990000005d9a000000a5999a5d2925413e00000051250000005d250000a6255d29413d,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_544 : Complete ledger (pack8_544.zip asks8_544) :=
    (severalTenRequests k8_544_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_40

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1285_0 : manyTenRequests ledger ((pack8_1285.zip asks8_1285).drop 0) [
  0x9d410000008d0000469d41512629000000009d410000008d0000469d41512a00007900009d0000410000419d7952a55129250000000000009d4151262900000000009d41512a000000410000419d52a551292500000000009d410000008d0000469d41512629000000009d410000008d0000469d41512a00008d0000008d4100000039419d52a55129257935,
  0x39000000397935,
  0x7935,
  0x452529000000359d41,
  0x0,
  0x0,
  0x9d41,
  0x0,
  0x0,
  0xa5512925,
  0x0,
  0x0,
  0x3d009d0039,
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
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1285 : Complete ledger (pack8_1285.zip asks8_1285) :=
    (severalTenRequests k8_1285_0
    (endOf ledger))
end DFlat.Cartwheel

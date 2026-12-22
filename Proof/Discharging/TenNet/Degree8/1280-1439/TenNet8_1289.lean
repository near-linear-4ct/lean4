import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_40

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1289_0 : manyTenRequests ledger ((pack8_1289.zip asks8_1289).drop 0) [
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
  0xa5512925,
  0xa551292500000000009d41000000008d390000399d41512629000000009d41000000008d390000399d41512a0000008d390000009d0000418d3952a55129250000000045252900000000a55129259d410000009d418100000000a5512925000000a55129253d41000000a5512529000000a5512925419d000000a55100a55145252900000000a551292582000000a5512925000000a5512925829d418d393536,
  0x8235368d39,
  0x8d39,
  0x452529000000000000a551292535369d41,
  0x0,
  0x0,
  0x9d41,
  0x0,
  0x0,
  0xa5512925,
  0x0,
  0x0,
  0x9d0081000000813539,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1289 : Complete ledger (pack8_1289.zip asks8_1289) :=
    (severalTenRequests k8_1289_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_12

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_404_0 : manyTenRequests ledger ((pack8_404.zip asks8_404).drop 0) [
  0x0,
  0xa92a5126000000a726412da65129000000a82a2d4100000000ac9d4200ae42993eaa3d2d00ab9d000099ad393eaa3d4129a55125,
  0xa55129a6253d41,
  0x0,
  0xa5512925410000a651290000a551290000a55129a8994225000000a951269a00a6510000aa262da6519a29a7990000ac8d29a551ada7999a25413e0000a65129ab2500af26ae29ab25a799413d,
  0xa6512900a55125,
  0x0,
  0x0,
  0xa551292541000000a55129250000009929000000a5512a3e000099a55129254191000000a55129250000a651290000a5512a00a799a55129254100a8250000a92629a82541913d,
  0xa55125,
  0x0,
  0x0,
  0xa551292541,
  0x41,
  0x0,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0xa6512900a55125,
  0x3d41,
  0x0,
  0xa8994225000000a6519a29a79900a551aaa7999a25413e00a92500ab29a925a799413d,
  0x0,
  0x0,
  0x0,
  0xa5512925419100000000a55129254100a6250000a72629a62541913d,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_404 : Complete ledger (pack8_404.zip asks8_404) :=
    (severalTenRequests k8_404_0
    (endOf ledger))
end DFlat.Cartwheel

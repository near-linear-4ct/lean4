import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_22

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_731_0 : manyTenRequests ledger ((pack8_731.zip asks8_731).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x3d41,
  0x0,
  0xa5295da82599423e2d000000000000aa295d259a000000a5295d25000000552900a5295d00ab5100ad2aab515da929259a2d2ea6993e41000000a742992e0000a5295d0000a5295da742992d000000aa295d0000ac552900ab51a92925000000512a00ad2aab5125a5295d2d2ea699413d,
  0x0,
  0x0,
  0x0,
  0x913d00000000912d2e000000000000a5295d252d2e913da69941,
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
  0x41,
  0x0,
  0xa82599423e2d000000000000a5295d000000515da929259a2d2ea6993e41000000a742992d0000000000552900a929250000005125a5295d2d2ea699413d,
  0x0,
  0x0,
  0x0,
  0x913d00000000912d2e000000000000a5295d252d2e913da69941,
  0x0] = true := by decide +kernel

theorem verified8_731 : Complete ledger (pack8_731.zip asks8_731) :=
    (severalTenRequests k8_731_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_23

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_741_0 : manyTenRequests ledger ((pack8_741.zip asks8_741).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa5993e410000a599413d,
  0x0,
  0x0,
  0x0,
  0x3d009941,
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
  0x9d4100000000919d413d000000009d4100000000919d413d00009d000000269d41000091000091000099000026919d413d6d0000009d4100000000919d413d5d2e690000009d4100000000919d413d0000009d4100000000919d413d310000009d4100000000919d413d0000003e9d000000008d3e91000029000000008d3e91269d4100009900009d910000008d910000000026398da7990000290000a68d3926919d413da56d31692d,
  0x39,
  0x0,
  0x692d41,
  0x41,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_741 : Complete ledger (pack8_741.zip asks8_741) :=
    (severalTenRequests k8_741_0
    (endOf ledger))
end DFlat.Cartwheel

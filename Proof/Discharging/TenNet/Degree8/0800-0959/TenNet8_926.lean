import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_28

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_926_0 : manyTenRequests ledger ((pack8_926.zip asks8_926).drop 0) [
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
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x2d3100003100000039352925,
  0x3529,
  0x313d0000a5993e00a5993d4100003d000000a599413e0000a599413d2500000000a79942250000a99aa59925413e00000000a69942312500a599a825413d2d29,
  0x2d29,
  0x0,
  0x0,
  0x994100002d00003d00003d000000913da599412d2529,
  0x29,
  0x0] = true := by decide +kernel

theorem verified8_926 : Complete ledger (pack8_926.zip asks8_926) :=
    (severalTenRequests k8_926_0
    (endOf ledger))
end DFlat.Cartwheel

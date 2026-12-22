import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_28

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_927_0 : manyTenRequests ledger ((pack8_927.zip asks8_927).drop 0) [
  0x0,
  0x2529,
  0x29,
  0x0,
  0x0,
  0x29,
  0x29,
  0x0,
  0x0,
  0x0,
  0x3d410000003d2500000000a59925413e0000a625413d2d29,
  0x29,
  0x0,
  0x0,
  0x4100000000003d0099412d2529,
  0x29,
  0x0,
  0x0,
  0x29,
  0x29,
  0x0,
  0x0,
  0x29,
  0x29,
  0x0,
  0x0,
  0xa79939423529250000000000a6993936290000a6990000005955a575a6993929352541,
  0x25000000259d41,
  0x0,
  0x0,
  0xa59929352541,
  0x9d41] = true := by decide +kernel

theorem verified8_927 : Complete ledger (pack8_927.zip asks8_927) :=
    (severalTenRequests k8_927_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_13

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_418_0 : manyTenRequests ledger ((pack8_418.zip asks8_418).drop 0) [
  0x0,
  0x0,
  0x91000000a52541913d,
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
  0xa59900a7a5999a25413e00a62500a625a599413d,
  0x0,
  0x0,
  0x0,
  0x913d,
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

theorem verified8_418 : Complete ledger (pack8_418.zip asks8_418) :=
    (severalTenRequests k8_418_0
    (endOf ledger))
end DFlat.Cartwheel

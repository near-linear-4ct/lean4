import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_22

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_711_0 : manyTenRequests ledger ((pack8_711.zip asks8_711).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x39,
  0x0,
  0x390000008d00a59900a59985393e4100000085390000008539a599413d,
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
  0x3d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_711 : Complete ledger (pack8_711.zip asks8_711) :=
    (severalTenRequests k8_711_0
    (endOf ledger))
end DFlat.Cartwheel

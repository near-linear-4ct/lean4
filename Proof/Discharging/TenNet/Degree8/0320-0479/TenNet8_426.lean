import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_13

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_426_0 : manyTenRequests ledger ((pack8_426.zip asks8_426).drop 0) [
  0x85000000a551258539,
  0x0,
  0x0,
  0xa55129250000a6512900003d00003d912541,
  0x9d003d,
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
  0xa55125,
  0x41,
  0x0,
  0xa699422500a59900a8a5999a25413e00a72500a929a725a599413d,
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
  0x0] = true := by decide +kernel

theorem verified8_426 : Complete ledger (pack8_426.zip asks8_426) :=
    (severalTenRequests k8_426_0
    (endOf ledger))
end DFlat.Cartwheel

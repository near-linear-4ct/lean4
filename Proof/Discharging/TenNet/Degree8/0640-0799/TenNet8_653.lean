import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_20

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_653_0 : manyTenRequests ledger ((pack8_653.zip asks8_653).drop 0) [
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
  0xa55100009900a6993d00a83ea73d39a5514125,
  0x4125,
  0x0,
  0xa999422500a7990000ad398d00a551ad39ac8da7999a25413e000000a8429925000000a6398d26a79900ab8dad39aa9aa551a79925413d,
  0x0,
  0x0,
  0x0,
  0xa55100998d3e91412500000000008135003925410000000081a735a68d2541913d,
  0x81003900000091009d410000009d413d25,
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
  0x3539,
  0x39,
  0x0] = true := by decide +kernel

theorem verified8_653 : Complete ledger (pack8_653.zip asks8_653) :=
    (severalTenRequests k8_653_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_18

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_595_0 : manyTenRequests ledger ((pack8_595.zip asks8_595).drop 0) [
  0xa581393525,
  0x0,
  0xa58139a699263536410000000000a58139a899423536000000003d810000aa750000ac913eab3da9758182393600000000af3e3aae3d8d9100a77500b03aae913d81ad39354125,
  0x8d008135250000000000009d003d41352536000000008235000082000000914100009100009da53d41823525368d39,
  0x39,
  0x0,
  0xa5398135364125,
  0x41,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa5514125,
  0x25,
  0x0,
  0xa699000000aa8e39a98da6999a25413e000000a799422500a69900a89aa551a69925413d,
  0x0,
  0x0,
  0x0,
  0x8141000081000000813d000000353d914125,
  0x810039,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_595 : Complete ledger (pack8_595.zip asks8_595) :=
    (severalTenRequests k8_595_0
    (endOf ledger))
end DFlat.Cartwheel

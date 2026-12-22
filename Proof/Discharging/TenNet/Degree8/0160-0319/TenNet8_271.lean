import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_8

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_271_0 : manyTenRequests ledger ((pack8_271.zip asks8_271).drop 0) [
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
  0x0,
  0xa631a7394225350000a82635a52541,
  0xa62942359d250000a5252641,
  0x0,
  0x0,
  0xac81360000ac8136ab422500a799a626a52541a93da839aa35,
  0xaa81313699a7412600000041260000004126ab3681af3d3a0000b53da741260000000042999db53dae4131a8813500b03ead41ac3d00009db03eac3dad4135a9813900a62900a6290000b39d42b63da629aa8131360000b39d420000b39d42ab3681af3d3aa54100000000b49d313e99b242b53da881a5413500b03eb142ac3d0000a62931b03eb142ac3d35a981a5413925,
  0xab3a3d410000aa3d41a781350000a7813500a881a9413d390000a781350000a62935a88139a54125,
  0xa7813500a88139000000a93a368100a629a881390000a6293100a541a62939a7813525] = true := by decide +kernel

theorem verified8_271 : Complete ledger (pack8_271.zip asks8_271) :=
    (severalTenRequests k8_271_0
    (endOf ledger))
end DFlat.Cartwheel

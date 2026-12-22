import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_23

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_760_0 : manyTenRequests ledger ((pack8_760.zip asks8_760).drop 0) [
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
  0x3d00008d00008d00008d993d393600008d00009100008d993d0000003e00a69d41990000004100004100a6419d3e998d0000a7419d0000a7419da5918da8993d3935,
  0x0,
  0x0,
  0xa59939253541,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x4135000000a581363d0000a5813d3539,
  0x0,
  0xb3993e42813a3500000000a8818d3e3600a581000000b3994282a581b28d3e3539000000b181af8d3a350000b081a68d36ae35393d0000003d00a79900a7993d393e0000a7993e000000a9818d3aa7993d000000ad9a8100ac9aa8818da7993e0000ab258ea68db081a7993d390000b49aa7993e0000b181af8d3aa7993d000000aa752582a58100b49aa581a799b28d3eae3d39353641,
  0xa78d813a35000000a68d813600000000993da88da94182a5813539,
  0x0,
  0x0,
  0xa79925423536000000a699250000a58139a6990000003d810000a87582a58139a69925353641,
  0x8235368d39,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_760 : Complete ledger (pack8_760.zip asks8_760) :=
    (severalTenRequests k8_760_0
    (endOf ledger))
end DFlat.Cartwheel

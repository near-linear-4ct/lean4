import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_25

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_814_0 : manyTenRequests ledger ((pack8_814.zip asks8_814).drop 0) [
  0x0,
  0x0,
  0x0,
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
  0xa78d813a35000000a68d81360000a875a98d82a5813539,
  0x0,
  0x0,
  0xa79925423536000000a699250000005d290000003d810000a87582a58139a69925353641,
  0x8235368d39,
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
  0x0] = true := by decide +kernel

theorem verified8_814 : Complete ledger (pack8_814.zip asks8_814) :=
    (severalTenRequests k8_814_0
    (endOf ledger))
end DFlat.Cartwheel

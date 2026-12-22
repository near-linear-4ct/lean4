import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_35

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1142_0 : manyTenRequests ledger ((pack8_1142.zip asks8_1142).drop 0) [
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
  0x3d00003d00a79900a7993d39413e00000000a98d813a35000000b081ae8d3a353d000000a8818d3e00a581000000b3994282a581b18d3e3500af81a68dad353d390000a7993e000000a9818d3aa7993d000000ac9a8100ab9aa8818da7993e0000b2758ea68daf81a7993d390000b49aa7993e0000b081ae8d3aa7993d0000aa7582a58100b49aa581a799b18d3ead3d39354136,
  0xa88d813a35000000a78d81360000a97500a575aa8d3182a6813539,
  0x0,
  0x0,
  0xa53175393500a7990000003d810000a6813100002da5317539a799354136,
  0x8235368d39,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1142 : Complete ledger (pack8_1142.zip asks8_1142) :=
    (severalTenRequests k8_1142_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_31

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1008_0 : manyTenRequests ledger ((pack8_1008.zip asks8_1008).drop 0) [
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
  0x35,
  0xa68d393d0000a7993d00a79900a68da7993d39413e00000000a799413d0000a9813d7539000000a7993d41000000af8d413eab3d0000aa8d3eab3d753935000000a799413d000000a8818d0000a8818da799413e00a68d00a68da79941ad813d39000000ac8d3a3d0000a581af8d3eab3d390000b09aa7993e0000ae81ac8d3aa7993d00a58100b09aa581a799af8d3eab3d3941353100003d000000a799413e0000a799413d000000a981413e00a9813d753900003d0000a7993e0000ac8d3aa7993d410000af8d00a799af8d413eab3d000000a58141aa8d3eab3d753935000000a799413d000000a799413e0000a79941ad813d00000000a7998d00a88da79981413e0000a79941ad813d7639000000ac8d3a3d0000b09aa7993e0000ae81ac8d3aa7993d410000af8d3ea581ab3d0000b09aa799af8dab3d3ea581413935316d36,
  0x6d31813a3500000000006d318136000000310000316d82a5813539] = true := by decide +kernel

theorem verified8_1008 : Complete ledger (pack8_1008.zip asks8_1008) :=
    (severalTenRequests k8_1008_0
    (endOf ledger))
end DFlat.Cartwheel

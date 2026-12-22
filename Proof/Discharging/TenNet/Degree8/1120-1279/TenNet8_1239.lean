import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_38

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1239_0 : manyTenRequests ledger ((pack8_1239.zip asks8_1239).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xae8d413eaa3d3935000000a5753135000000b27536310000a5317500a68100b176a57531ae8d3e3539000000ac8d3a0000a575ac8d3a313500a78d0000a78daf753631aa35393d00003d0000a8990000ad8136a8993d3e390000a8993e0000ac8d3aa8993d0000a899ae8d3eaa3d00a68100a899a681a98d3eaa3d7539350000003d00b08d00a8993d393e0000a8993e00af75a8993d0000a899b08d3e00ad81a8993db2753936ab35314132,
  0xa781753631390000a575310000a681000000a88d76a57582a68131323935,
  0x0,
  0x0,
  0xa575313500000000a699753631000000a78175320000a69976a575313541,
  0x81353100000000a57531358d39,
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
  0xa88d9a3132a699413e00000000a74299313200000000a535753132a699413d,
  0x0,
  0x0,
  0x0,
  0x8135310000008135000000910000998135314132,
  0x39,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_1239 : Complete ledger (pack8_1239.zip asks8_1239) :=
    (severalTenRequests k8_1239_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_26

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_844_0 : manyTenRequests ledger ((pack8_844.zip asks8_844).drop 0) [
  0x250000250000256d31,
  0x0,
  0x0,
  0x425125,
  0x256d31,
  0x0,
  0x0,
  0x41000000415125,
  0x0,
  0x310000006d313d00000031a5993e0000006d31a5993d41000000a799420000006d31a599413e0000006d310000006d31a599413d0000310000a7990000006d31a599413e00a6990000006d31a599413d425125,
  0x5125,
  0x0,
  0x0,
  0x6d3100006d000000816d31410000006d31000000916d00009100003d00003d916d31410000310000006d31000000916d00009100003d00003d916d3141425125,
  0x5125008100003500000035512539,
  0x0,
  0x0,
  0x425125,
  0x25,
  0x0,
  0x0,
  0x5125,
  0x25,
  0x0,
  0x0,
  0x25,
  0x0,
  0xa5993d41000000a599413e0000a599413d00000000a599413e0000a599413d425125,
  0x0,
  0x0,
  0x0,
  0x425125] = true := by decide +kernel

theorem verified8_844 : Complete ledger (pack8_844.zip asks8_844) :=
    (severalTenRequests k8_844_0
    (endOf ledger))
end DFlat.Cartwheel

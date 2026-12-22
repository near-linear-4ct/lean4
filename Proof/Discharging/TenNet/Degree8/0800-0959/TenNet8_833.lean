import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_26

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_833_0 : manyTenRequests ledger ((pack8_833.zip asks8_833).drop 0) [
  0x0,
  0x0,
  0x35410000008135000000008135425125,
  0x250000250000258135,
  0x0,
  0x0,
  0x4100003500000035425125,
  0x250000250000258135,
  0x0,
  0x0,
  0x5125,
  0x0,
  0x5131323d0000a5993e00000000513132a5993d41000000000000a88d9a3132a599413e00000000a699423132000000a79a3132a599413d00000000000000a88d9a3132a599413e00a699000000a79a3132a599413d425125,
  0x25,
  0x0,
  0x0,
  0x9941000000913d00000000913d425125,
  0x0,
  0x0,
  0x0,
  0x25,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x25,
  0x0,
  0xa5993d41000000a599413e0000a599413d00000000a599413e0000a599413d425125,
  0x0] = true := by decide +kernel

theorem verified8_833 : Complete ledger (pack8_833.zip asks8_833) :=
    (severalTenRequests k8_833_0
    (endOf ledger))
end DFlat.Cartwheel

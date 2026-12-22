import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_23

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_749_0 : manyTenRequests ledger ((pack8_749.zip asks8_749).drop 0) [
  0x8d00813500000000a53175a6813536000000820000a5317500a775a6818235368d39,
  0x39,
  0x0,
  0xa6990000a53981a69925353641,
  0x41,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x41,
  0x0,
  0xa82599423e000000ac8d0000ad8e39ac8d259aa6993e410000a742990000a58d3900aa8d00ab8ea58d3925a99aa699413d,
  0x0,
  0x0,
  0x0,
  0x35000035810000003d00913500009900003d0099358141,
  0x810039,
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
  0xa5993e410000a599413d] = true := by decide +kernel

theorem verified8_749 : Complete ledger (pack8_749.zip asks8_749) :=
    (severalTenRequests k8_749_0
    (endOf ledger))
end DFlat.Cartwheel

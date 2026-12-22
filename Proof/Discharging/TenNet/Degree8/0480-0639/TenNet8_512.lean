import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_16

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_512_0 : manyTenRequests ledger ((pack8_512.zip asks8_512).drop 0) [
  0x0,
  0x850000a551410000a551000099003da551413a85250000a5510000a999a89d00a699a79d3d3ea5514125000041003e0000a5513eaa41258539,
  0x3d41000085000000003d41852539,
  0x0,
  0x853941250000008d2500a799008d0000a7990000a551a7993a859a00aea7999a8d2541000000a999420000a99942852500a7990000008e9aa7998500a55100af8ea551ae8da7999ab0852541393e00000085008d2500008da79900a551a7990000ab9aa5513aa79985ac8d2541000000a89942250000aa5126a79900ad8ea68dab9aa551a7992541000000a842990000a842998e25000000aa51268ea799b0254185393d,
  0x39000085000000a55141853925,
  0x0,
  0x0,
  0x3d00003d914125,
  0x41003d25,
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
  0xa5514125,
  0x25,
  0x0,
  0xa6990000a98da551a6999a25413e000000a799422500a69900a89aa551a69925413d,
  0x0,
  0x0,
  0x0,
  0x913d,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_512 : Complete ledger (pack8_512.zip asks8_512) :=
    (severalTenRequests k8_512_0
    (endOf ledger))
end DFlat.Cartwheel

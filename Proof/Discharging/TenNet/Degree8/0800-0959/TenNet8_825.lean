import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_25

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_825_0 : manyTenRequests ledger ((pack8_825.zip asks8_825).drop 0) [
  0x0,
  0x0,
  0x0,
  0x31410000007531000000007531425125,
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
  0x39,
  0x4100003100000031425125,
  0x253531,
  0x0,
  0x0,
  0x5125,
  0x3531,
  0x0,
  0x0,
  0x3d000000513925,
  0x0,
  0x518d3e3900000000518ea58d393d00000000ab9aa6998d393e00a69900000051a6998ea58d393d4100000000ac8d423e39000000a8998ea58d393d0000a6993e0000a78d3aa6993d0000a699aa8d3e00a98ea58da6993d39410000ad3d39000000ac8d3e3900ad393d0000a6993e0000a78d3aa6993dae3941425125,
  0x5139000000000000a53d8d35393a5125,
  0x0,
  0x0,
  0x5125,
  0x5125] = true := by decide +kernel

theorem verified8_825 : Complete ledger (pack8_825.zip asks8_825) :=
    (severalTenRequests k8_825_0
    (endOf ledger))
end DFlat.Cartwheel

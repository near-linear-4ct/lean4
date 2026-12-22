import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_21

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_696_0 : manyTenRequests ledger ((pack8_696.zip asks8_696).drop 0) [
  0x7900000000a699254279350000a599250000a59900000000ac55aa5100a951a855292a2d750081a59925367900003100a59900a5993125000000000000393d8d000000393d000000390000393d3e8d91760082007531a5990000005500a8552900000000003d39000000398dad3d912b510000000000393d8d000000393d000039ab3d8d91760082ac55aa510000003d390000003d39000039ae3d8d91a951a855292a2da77531a59925793541,
  0x8d000000798d390000008d3900008d000000009d4100918d397935,
  0x35,
  0x0,
  0x793541,
  0x41,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x3d41,
  0x0,
  0x853999423e000000008539000000a88d2500008e85399aa5993e41000000a6429900008e853900000035390000a79a3985a599413d,
  0x0,
  0x0,
  0x0,
  0x91000000994139,
  0x8d0039,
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
  0x0] = true := by decide +kernel

theorem verified8_696 : Complete ledger (pack8_696.zip asks8_696) :=
    (severalTenRequests k8_696_0
    (endOf ledger))
end DFlat.Cartwheel

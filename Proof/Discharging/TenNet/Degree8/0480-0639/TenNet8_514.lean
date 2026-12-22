import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_16

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_514_0 : manyTenRequests ledger ((pack8_514.zip asks8_514).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa741260000009da741263d390000a83d3a00000099a83d3a4100a942a541a63d3925,
  0x3d000000a5393d4125,
  0x0,
  0xa68d393d0000a7990000a7992600aa9aa7998d393e00000000a851268d3aa79900a79900b126a7998ea68d393d41000000ac423e390000b08d3aad393d00000000a799af8d3a9a3e00a79900ae81a551a799a98d3a3dab394125,
  0xa53d8d3900000000a73d8d41000000993d00a53d8d00a89da63d00a93ea89da53d8d41393a25,
  0x0,
  0x0,
  0xa699a5514125,
  0x398d25,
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
  0xa551413a8525000000a55141250000003ea641258539,
  0x41000000852539,
  0x0,
  0x3941250000008d00000000a6993a859a0000a6999a8d254100000000a89942852500a69900a699850000a551ab8da6999aac852541393e0000008d2500a69900a6990000a5513aa69985aa8d2541000000a799422500a69900a99aa551a699254100000000a742998e2500008ea699ac254185393d,
  0x853925] = true := by decide +kernel

theorem verified8_514 : Complete ledger (pack8_514.zip asks8_514) :=
    (severalTenRequests k8_514_0
    (endOf ledger))
end DFlat.Cartwheel

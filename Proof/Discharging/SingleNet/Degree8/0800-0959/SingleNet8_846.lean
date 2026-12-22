import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_846 : Items := [
  ([5,7,8,7,7,5,8,8],[],[]),
  ([5,7,8,7,7,6,5,8],[],[]),
  ([5,7,8,7,7,6,6,6],unpack 54 156485892091864301569533636177930240289627011097352841904161430679026817189426580164363870054446912444912103677823409727299266081153237201532561,[]),
  ([5,7,8,7,7,6,6,7],[],[]),
  ([5,7,8,7,7,6,6,8],[],[]),
  ([5,7,8,7,7,6,7,6],[],[]),
  ([5,7,8,7,7,6,7,7],[],[]),
  ([5,7,8,7,7,6,7,8],[],[]),
  ([5,7,8,7,7,6,8,6],[],[]),
  ([5,7,8,7,7,6,8,7],[],[]),
  ([5,7,8,7,7,6,8,8],[],[]),
  ([5,7,8,7,7,7,5,8],[],[]),
  ([5,7,8,7,7,7,6,6],[],[]),
  ([5,7,8,7,7,7,6,7],[],[]),
  ([5,7,8,7,7,7,6,8],[],[]),
  ([5,7,8,7,7,7,7,6],[],[]),
  ([5,7,8,7,7,7,7,7],[],[]),
  ([5,7,8,7,7,7,7,8],[],[]),
  ([5,7,8,7,7,7,8,6],[],[]),
  ([5,7,8,7,7,7,8,7],[],[]),
  ([5,7,8,7,7,7,8,8],[],[]),
  ([5,7,8,7,7,8,5,8],[],[]),
  ([5,7,8,7,7,8,6,6],[],[]),
  ([5,7,8,7,7,8,6,7],[],[]),
  ([5,7,8,7,7,8,6,8],[],[]),
  ([5,7,8,7,7,8,7,6],[],[]),
  ([5,7,8,7,7,8,7,7],[],[]),
  ([5,7,8,7,7,8,7,8],[],[]),
  ([5,7,8,7,7,8,8,6],[],[]),
  ([5,7,8,7,7,8,8,7],[],[]),
  ([5,7,8,7,7,8,8,8],[],[])]

private theorem k8_846_0 : Single.inspectRequests (items8_846.drop 0) [
  0x0,
  0x413d00005100000000413d513925,
  0x7935518d3e3900000000518d3a00000000007935518ea58d393d0000a69900007900ab9aa6998d393e000000000079358d3aa69900a6990000007935a6998ea58d393d4100000000ac8d423e39000000000079358d3a0000000079358ea58d393d00000000a6993d393e0000a6993d0000aa8d3e00a98ea58da6993d39350000003d00aa8d00a6993d393e0000a6993d0000aa8d3eae3d393579410000ad3d39000000ac8d3e3900a799ad393d0000a6993e0000a88d3aa6993daf3941425125,
  0x7935513900000000007935393a00000000007935393a5125,
  0x25,
  0x425125,
  0x390000008d5125,
  0x0] = true := by decide +kernel

private theorem k8_846_8 : Single.inspectRequests (items8_846.drop 8) [
  0x0,
  0x0,
  0x0,
  0x41000000415125,
  0x3d4100003d0000003d42512500000051258500000000393d410000390000393d00000000393e0000393d42512535,
  0x35,
  0x0,
  0x5125000025910035] = true := by decide +kernel

private theorem k8_846_16 : Single.inspectRequests (items8_846.drop 16) [
  0x3581,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_846_24 : Single.inspectRequests (items8_846.drop 24) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem solved8_846 : Checked items8_846 :=
  Single.advanceRequests k8_846_0 (
  Single.advanceRequests k8_846_8 (
  Single.advanceRequests k8_846_16 (
  Single.advanceRequests k8_846_24 (
  Single.stop))))
end DFlat.Flat

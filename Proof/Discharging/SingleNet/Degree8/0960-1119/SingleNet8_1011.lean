import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_1011 : Items := [
  ([5,8,7,7,7,5,8,8],[],[]),
  ([5,8,7,7,7,6,6,6],unpack 42 717017773731177699687098440745244091830360767408703323719871214637107061975340457749864568070355603036593534609,[]),
  ([5,8,7,7,7,6,6,7],[],[]),
  ([5,8,7,7,7,6,6,8],[],[]),
  ([5,8,7,7,7,6,7,6],[],[]),
  ([5,8,7,7,7,6,7,7],[],[]),
  ([5,8,7,7,7,6,7,8],[],[]),
  ([5,8,7,7,7,6,8,6],[],[]),
  ([5,8,7,7,7,6,8,7],[],[]),
  ([5,8,7,7,7,6,8,8],[],[]),
  ([5,8,7,7,7,7,6,6],unpack 3 197285,[]),
  ([5,8,7,7,7,7,6,7],[],[]),
  ([5,8,7,7,7,7,6,8],[],[]),
  ([5,8,7,7,7,7,7,6],[],[]),
  ([5,8,7,7,7,7,7,7],[],[]),
  ([5,8,7,7,7,7,7,8],[],[]),
  ([5,8,7,7,7,7,8,6],[],[]),
  ([5,8,7,7,7,7,8,7],[],[]),
  ([5,8,7,7,7,7,8,8],[],[]),
  ([5,8,7,7,7,8,6,6],[],[]),
  ([5,8,7,7,7,8,6,7],[],[]),
  ([5,8,7,7,7,8,6,8],[],[]),
  ([5,8,7,7,7,8,7,6],[],[]),
  ([5,8,7,7,7,8,7,7],[],[]),
  ([5,8,7,7,7,8,7,8],[],[]),
  ([5,8,7,7,7,8,8,6],[],[]),
  ([5,8,7,7,7,8,8,7],[],[]),
  ([5,8,7,7,7,8,8,8],[],[]),
  ([5,8,7,7,8,5,8,8],[],[]),
  ([5,8,7,7,8,6,6,6],[],[]),
  ([5,8,7,7,8,6,6,7],[],[]),
  ([5,8,7,7,8,6,6,8],[],[]),
  ([5,8,7,7,8,6,7,6],[],[]),
  ([5,8,7,7,8,6,7,7],[],[]),
  ([5,8,7,7,8,6,7,8],[],[]),
  ([5,8,7,7,8,6,8,6],[],[]),
  ([5,8,7,7,8,6,8,7],[],[]),
  ([5,8,7,7,8,6,8,8],[],[])]

private theorem k8_1011_0 : Single.inspectRequests (items8_1011.drop 0) [
  0x0,
  0xa89942358d3e3900000000a999358ea58d393d0000003d00a69900a6993d393e0000a6993e000000a7258d3aa6993d0000a69900ab9aa6998d3e0000aa258ea58da6993d3935410000000000a6993d39413e000000ad3d394135790000000000a6993d39413e0000003d00003d00a69900a6993d39413e79000000a58d393d0000a6993d000000a6998d3e00a58da6993d39410000ad393d0000a6993d000000a6998d3ead3d3941ac75793531,
  0x7900003531,
  0x31,
  0x790031,
  0x790031,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1011_8 : Single.inspectRequests (items8_1011.drop 8) [
  0x0,
  0x0,
  0xa599413e0000a599413d00003d3500003d000000a599413e0000a599413d3985000000a599413e0000a599413d31,
  0x31,
  0x0,
  0x3175,
  0x8175,
  0x0] = true := by decide +kernel

private theorem k8_1011_16 : Single.inspectRequests (items8_1011.drop 16) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1011_24 : Single.inspectRequests (items8_1011.drop 24) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1011_32 : Single.inspectRequests (items8_1011.drop 32) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem solved8_1011 : Checked items8_1011 :=
  Single.advanceRequests k8_1011_0 (
  Single.advanceRequests k8_1011_8 (
  Single.advanceRequests k8_1011_16 (
  Single.advanceRequests k8_1011_24 (
  Single.advanceRequests k8_1011_32 (
  Single.stop)))))
end DFlat.Flat

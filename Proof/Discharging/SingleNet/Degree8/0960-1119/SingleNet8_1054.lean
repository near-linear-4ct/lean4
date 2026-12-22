import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_1054 : Items := [
  ([5,8,8,7,7,6,6,6],unpack 12 377947164974430317284403525265,[]),
  ([5,8,8,7,7,6,6,7],[],[]),
  ([5,8,8,7,7,6,6,8],[],[]),
  ([5,8,8,7,7,6,7,6],[],[]),
  ([5,8,8,7,7,6,7,7],[],[]),
  ([5,8,8,7,7,6,7,8],[],[]),
  ([5,8,8,7,7,6,8,6],[],[]),
  ([5,8,8,7,7,6,8,7],[],[]),
  ([5,8,8,7,7,6,8,8],[],[]),
  ([5,8,8,7,7,7,6,6],[],[]),
  ([5,8,8,7,7,7,6,7],[],[]),
  ([5,8,8,7,7,7,6,8],[],[]),
  ([5,8,8,7,7,7,7,6],[],[]),
  ([5,8,8,7,7,7,7,7],[],[]),
  ([5,8,8,7,7,7,7,8],[],[]),
  ([5,8,8,7,7,7,8,6],[],[]),
  ([5,8,8,7,7,7,8,7],[],[]),
  ([5,8,8,7,7,7,8,8],[],[]),
  ([5,8,8,7,7,8,6,6],[],[]),
  ([5,8,8,7,7,8,6,7],[],[]),
  ([5,8,8,7,7,8,6,8],[],[]),
  ([5,8,8,7,7,8,7,6],[],[]),
  ([5,8,8,7,7,8,7,7],[],[]),
  ([5,8,8,7,7,8,7,8],[],[]),
  ([5,8,8,7,7,8,8,6],[],[]),
  ([5,8,8,7,7,8,8,7],[],[]),
  ([5,8,8,7,7,8,8,8],[],[]),
  ([5,8,8,7,8,6,6,6],[],[]),
  ([5,8,8,7,8,6,6,7],[],[]),
  ([5,8,8,7,8,6,6,8],[],[])]

private theorem k8_1054_0 : Single.inspectRequests (items8_1054.drop 0) [
  0xa58d393d0000a6993d000000a6998d3e00a58da6993d3941350000000000a6993d39413e0000a7393d0000a6993d000000a6998d3ea73d39413579,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1054_8 : Single.inspectRequests (items8_1054.drop 8) [
  0x0,
  0x8500003d35,
  0x0,
  0x0,
  0x35,
  0x81,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1054_16 : Single.inspectRequests (items8_1054.drop 16) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1054_24 : Single.inspectRequests (items8_1054.drop 24) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem solved8_1054 : Checked items8_1054 :=
  Single.advanceRequests k8_1054_0 (
  Single.advanceRequests k8_1054_8 (
  Single.advanceRequests k8_1054_16 (
  Single.advanceRequests k8_1054_24 (
  Single.stop))))
end DFlat.Flat

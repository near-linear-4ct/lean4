import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_1019 : Items := [
  ([5,8,7,8,6,6,6,6],unpack 34 176701552684244847734521390177082621911030865505762575677147356990447003368314307756761735,[]),
  ([5,8,7,8,6,6,6,7],unpack 4 85271175,[]),
  ([5,8,7,8,6,6,6,8],[],[]),
  ([5,8,7,8,6,6,7,6],unpack 3 197285,[]),
  ([5,8,7,8,6,6,7,7],[],[]),
  ([5,8,7,8,6,6,7,8],[],[]),
  ([5,8,7,8,6,6,8,6],[],[]),
  ([5,8,7,8,6,6,8,7],[],[]),
  ([5,8,7,8,6,6,8,8],[],[]),
  ([5,8,7,8,6,7,6,6],[],[]),
  ([5,8,7,8,6,7,6,7],[],[]),
  ([5,8,7,8,6,7,6,8],[],[]),
  ([5,8,7,8,6,7,7,6],[],[]),
  ([5,8,7,8,6,7,7,7],[],[]),
  ([5,8,7,8,6,7,7,8],[],[]),
  ([5,8,7,8,6,7,8,6],[],[]),
  ([5,8,7,8,6,7,8,7],[],[]),
  ([5,8,7,8,6,7,8,8],[],[]),
  ([5,8,7,8,6,8,6,6],[],[]),
  ([5,8,7,8,6,8,6,7],[],[]),
  ([5,8,7,8,6,8,6,8],[],[]),
  ([5,8,7,8,6,8,7,6],[],[]),
  ([5,8,7,8,6,8,7,7],[],[]),
  ([5,8,7,8,6,8,7,8],[],[]),
  ([5,8,7,8,6,8,8,6],[],[]),
  ([5,8,7,8,6,8,8,7],[],[]),
  ([5,8,7,8,6,8,8,8],[],[]),
  ([5,8,7,8,7,5,8,8],[],[]),
  ([5,8,7,8,7,6,6,6],unpack 8 5499855105509491365,[]),
  ([5,8,7,8,7,6,6,7],[],[]),
  ([5,8,7,8,7,6,6,8],[],[]),
  ([5,8,7,8,7,6,7,6],[],[]),
  ([5,8,7,8,7,6,7,7],[],[]),
  ([5,8,7,8,7,6,7,8],[],[]),
  ([5,8,7,8,7,6,8,6],[],[]),
  ([5,8,7,8,7,6,8,7],[],[]),
  ([5,8,7,8,7,6,8,8],[],[]),
  ([5,8,7,8,7,7,6,6],[],[]),
  ([5,8,7,8,7,7,6,7],[],[]),
  ([5,8,7,8,7,7,6,8],[],[])]

private theorem k8_1019_0 : Single.inspectRequests (items8_1019.drop 0) [
  0xaa8d3a353d000000a581ac8d3e3500a68da9353d390000a7993d000000a8818da7993e00ab81a7993d390000a7993e0000aa8d3aa7993d00a58100a581a799ac8d3ea93d39354136,
  0xa5813539,
  0x0,
  0xa59925354136,
  0x39,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1019_8 : Single.inspectRequests (items8_1019.drop 8) [
  0x0,
  0x3d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1019_16 : Single.inspectRequests (items8_1019.drop 16) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1019_24 : Single.inspectRequests (items8_1019.drop 24) [
  0x0,
  0x0,
  0x0,
  0x0,
  0xa5993d39413e7900000000a5993d39410000a6393d0000a5993d000000a5998d3ea63d39417935,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1019_32 : Single.inspectRequests (items8_1019.drop 32) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem solved8_1019 : Checked items8_1019 :=
  Single.advanceRequests k8_1019_0 (
  Single.advanceRequests k8_1019_8 (
  Single.advanceRequests k8_1019_16 (
  Single.advanceRequests k8_1019_24 (
  Single.advanceRequests k8_1019_32 (
  Single.stop)))))
end DFlat.Flat

import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_977 : Items := [
  ([5,8,6,8,7,6,8,8],[],[]),
  ([5,8,6,8,7,7,6,6],unpack 3 197285,[]),
  ([5,8,6,8,7,7,6,7],[],[]),
  ([5,8,6,8,7,7,6,8],[],[]),
  ([5,8,6,8,7,7,7,6],[],[]),
  ([5,8,6,8,7,7,7,7],[],[]),
  ([5,8,6,8,7,7,7,8],[],[]),
  ([5,8,6,8,7,7,8,6],[],[]),
  ([5,8,6,8,7,7,8,7],[],[]),
  ([5,8,6,8,7,7,8,8],[],[]),
  ([5,8,6,8,7,8,6,6],[],[]),
  ([5,8,6,8,7,8,6,7],[],[]),
  ([5,8,6,8,7,8,6,8],[],[]),
  ([5,8,6,8,7,8,7,6],[],[]),
  ([5,8,6,8,7,8,7,7],[],[]),
  ([5,8,6,8,7,8,7,8],[],[]),
  ([5,8,6,8,7,8,8,6],[],[]),
  ([5,8,6,8,7,8,8,7],[],[]),
  ([5,8,6,8,7,8,8,8],[],[]),
  ([5,8,6,8,8,5,8,7],[],[]),
  ([5,8,6,8,8,5,8,8],[],[]),
  ([5,8,6,8,8,6,6,6],unpack 7 13557322061002385,[]),
  ([5,8,6,8,8,6,6,7],[],[]),
  ([5,8,6,8,8,6,6,8],[],[]),
  ([5,8,6,8,8,6,7,6],[],[]),
  ([5,8,6,8,8,6,7,7],[],[]),
  ([5,8,6,8,8,6,7,8],[],[]),
  ([5,8,6,8,8,6,8,6],[],[]),
  ([5,8,6,8,8,6,8,7],[],[]),
  ([5,8,6,8,8,6,8,8],[],[]),
  ([5,8,6,8,8,7,6,6],[],[]),
  ([5,8,6,8,8,7,6,7],[],[]),
  ([5,8,6,8,8,7,6,8],[],[]),
  ([5,8,6,8,8,7,7,6],[],[]),
  ([5,8,6,8,8,7,7,7],[],[]),
  ([5,8,6,8,8,7,7,8],[],[]),
  ([5,8,6,8,8,7,8,6],[],[]),
  ([5,8,6,8,8,7,8,7],[],[]),
  ([5,8,6,8,8,7,8,8],[],[])]

private theorem k8_977_0 : Single.inspectRequests (items8_977.drop 0) [
  0x0,
  0xa599413e0000a599413d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_977_8 : Single.inspectRequests (items8_977.drop 8) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_977_16 : Single.inspectRequests (items8_977.drop 16) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa58d393d0000a6993d000000a6998d3e00a58da6993d3941,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_977_24 : Single.inspectRequests (items8_977.drop 24) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x393e0000393d,
  0x0] = true := by decide +kernel

private theorem k8_977_32 : Single.inspectRequests (items8_977.drop 32) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem solved8_977 : Checked items8_977 :=
  Single.advanceRequests k8_977_0 (
  Single.advanceRequests k8_977_8 (
  Single.advanceRequests k8_977_16 (
  Single.advanceRequests k8_977_24 (
  Single.advanceRequests k8_977_32 (
  Single.stop)))))
end DFlat.Flat

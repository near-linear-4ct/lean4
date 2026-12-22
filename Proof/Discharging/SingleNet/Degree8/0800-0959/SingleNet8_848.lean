import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_848 : Items := [
  ([5,7,8,7,8,5,8,6],[],[]),
  ([5,7,8,7,8,5,8,7],[],[]),
  ([5,7,8,7,8,5,8,8],[],[]),
  ([5,7,8,7,8,6,5,8],[],[]),
  ([5,7,8,7,8,6,6,6],unpack 12 254177339193349700903794194065,[]),
  ([5,7,8,7,8,6,6,7],[],[]),
  ([5,7,8,7,8,6,6,8],[],[]),
  ([5,7,8,7,8,6,7,6],[],[]),
  ([5,7,8,7,8,6,7,7],[],[]),
  ([5,7,8,7,8,6,7,8],[],[]),
  ([5,7,8,7,8,6,8,6],[],[]),
  ([5,7,8,7,8,6,8,7],[],[]),
  ([5,7,8,7,8,6,8,8],[],[]),
  ([5,7,8,7,8,7,5,8],[],[]),
  ([5,7,8,7,8,7,6,6],[],[]),
  ([5,7,8,7,8,7,6,7],[],[]),
  ([5,7,8,7,8,7,6,8],[],[]),
  ([5,7,8,7,8,7,7,6],[],[]),
  ([5,7,8,7,8,7,7,7],[],[]),
  ([5,7,8,7,8,7,7,8],[],[]),
  ([5,7,8,7,8,7,8,6],[],[]),
  ([5,7,8,7,8,7,8,7],[],[]),
  ([5,7,8,7,8,7,8,8],[],[]),
  ([5,7,8,7,8,8,5,8],[],[]),
  ([5,7,8,7,8,8,6,6],[],[]),
  ([5,7,8,7,8,8,6,7],[],[]),
  ([5,7,8,7,8,8,6,8],[],[]),
  ([5,7,8,7,8,8,7,6],[],[]),
  ([5,7,8,7,8,8,7,7],[],[]),
  ([5,7,8,7,8,8,7,8],[],[]),
  ([5,7,8,7,8,8,8,6],[],[]),
  ([5,7,8,7,8,8,8,7],[],[]),
  ([5,7,8,7,8,8,8,8],[],[])]

private theorem k8_848_0 : Single.inspectRequests (items8_848.drop 0) [
  0x0,
  0x0,
  0x0,
  0x25,
  0xa58d393d4100000000a6993d3941000000a73941425125,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_848_8 : Single.inspectRequests (items8_848.drop 8) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x3d4100003d0000003d425125,
  0x0] = true := by decide +kernel

private theorem k8_848_16 : Single.inspectRequests (items8_848.drop 16) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_848_24 : Single.inspectRequests (items8_848.drop 24) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_848_32 : Single.inspectRequests (items8_848.drop 32) [
  0x0] = true := by decide +kernel

theorem solved8_848 : Checked items8_848 :=
  Single.advanceRequests k8_848_0 (
  Single.advanceRequests k8_848_8 (
  Single.advanceRequests k8_848_16 (
  Single.advanceRequests k8_848_24 (
  Single.advanceRequests k8_848_32 (
  Single.stop)))))
end DFlat.Flat

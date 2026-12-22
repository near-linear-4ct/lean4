import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_0 : Items := [
  ([5,5,5,5,5,5,5,7],unpack 1 0,[]),
  ([5,5,5,5,5,5,5,8],unpack 1 0,[]),
  ([5,5,5,5,5,5,6,7],unpack 1 0,[]),
  ([5,5,5,5,5,5,6,8],unpack 1 0,[]),
  ([5,5,5,5,5,5,7,6],unpack 1 0,[]),
  ([5,5,5,5,5,5,7,7],unpack 1 0,[]),
  ([5,5,5,5,5,5,7,8],unpack 1 0,[]),
  ([5,5,5,5,5,5,8,6],unpack 1 0,[]),
  ([5,5,5,5,5,5,8,7],unpack 1 0,[]),
  ([5,5,5,5,5,5,8,8],unpack 1 0,[]),
  ([5,5,5,5,5,6,5,7],unpack 1 0,[]),
  ([5,5,5,5,5,6,5,8],unpack 1 0,[]),
  ([5,5,5,5,5,6,6,7],unpack 1 0,[]),
  ([5,5,5,5,5,6,6,8],unpack 1 0,[]),
  ([5,5,5,5,5,6,7,6],unpack 1 0,[]),
  ([5,5,5,5,5,6,7,7],unpack 1 0,[]),
  ([5,5,5,5,5,6,7,8],unpack 1 0,[]),
  ([5,5,5,5,5,6,8,6],unpack 1 0,[]),
  ([5,5,5,5,5,6,8,7],unpack 1 0,[]),
  ([5,5,5,5,5,6,8,8],unpack 1 0,[]),
  ([5,5,5,5,5,7,5,6],unpack 1 0,[]),
  ([5,5,5,5,5,7,5,7],unpack 1 0,[]),
  ([5,5,5,5,5,7,5,8],unpack 1 0,[]),
  ([5,5,5,5,5,7,6,6],unpack 1 0,[]),
  ([5,5,5,5,5,7,6,7],unpack 1 0,[]),
  ([5,5,5,5,5,7,6,8],unpack 1 0,[]),
  ([5,5,5,5,5,7,7,6],unpack 1 0,[]),
  ([5,5,5,5,5,7,7,7],unpack 1 0,[]),
  ([5,5,5,5,5,7,7,8],unpack 1 0,[]),
  ([5,5,5,5,5,7,8,6],unpack 1 0,[]),
  ([5,5,5,5,5,7,8,7],unpack 1 0,[]),
  ([5,5,5,5,5,7,8,8],unpack 1 0,[]),
  ([5,5,5,5,5,8,5,6],unpack 1 0,[]),
  ([5,5,5,5,5,8,5,7],unpack 1 0,[]),
  ([5,5,5,5,5,8,5,8],unpack 1 0,[])]

private theorem k8_0_0 : Single.inspectRequests (items8_0.drop 0) [
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5] = true := by decide +kernel

private theorem k8_0_8 : Single.inspectRequests (items8_0.drop 8) [
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5] = true := by decide +kernel

private theorem k8_0_16 : Single.inspectRequests (items8_0.drop 16) [
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5] = true := by decide +kernel

private theorem k8_0_24 : Single.inspectRequests (items8_0.drop 24) [
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5,
  0xa5] = true := by decide +kernel

private theorem k8_0_32 : Single.inspectRequests (items8_0.drop 32) [
  0xa5,
  0xa5,
  0xa5] = true := by decide +kernel

theorem solved8_0 : Checked items8_0 :=
  Single.advanceRequests k8_0_0 (
  Single.advanceRequests k8_0_8 (
  Single.advanceRequests k8_0_16 (
  Single.advanceRequests k8_0_24 (
  Single.advanceRequests k8_0_32 (
  Single.stop)))))
end DFlat.Flat

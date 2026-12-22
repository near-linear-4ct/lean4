import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_1330 : Items := [
  ([6,6,8,8,7,6,7,7],[],[]),
  ([6,6,8,8,7,6,7,8],[],[]),
  ([6,6,8,8,7,6,8,7],[],[]),
  ([6,6,8,8,7,6,8,8],[],[]),
  ([6,6,8,8,7,7,6,7],[],[]),
  ([6,6,8,8,7,7,6,8],[],[]),
  ([6,6,8,8,7,7,7,7],[],[]),
  ([6,6,8,8,7,7,7,8],[],[]),
  ([6,6,8,8,7,7,8,7],[],[]),
  ([6,6,8,8,7,7,8,8],[],[]),
  ([6,6,8,8,7,8,6,7],[],[]),
  ([6,6,8,8,7,8,6,8],[],[]),
  ([6,6,8,8,7,8,7,7],[],[]),
  ([6,6,8,8,7,8,7,8],[],[]),
  ([6,6,8,8,7,8,8,7],[],[]),
  ([6,6,8,8,7,8,8,8],[],[]),
  ([6,6,8,8,8,6,7,7],[],[]),
  ([6,6,8,8,8,6,7,8],[],[]),
  ([6,6,8,8,8,6,8,7],[],[]),
  ([6,6,8,8,8,6,8,8],[],[]),
  ([6,6,8,8,8,7,6,7],[],[]),
  ([6,6,8,8,8,7,6,8],[],[]),
  ([6,6,8,8,8,7,7,7],[],[]),
  ([6,6,8,8,8,7,7,8],[],[]),
  ([6,6,8,8,8,7,8,7],[],[]),
  ([6,6,8,8,8,7,8,8],[],[]),
  ([6,6,8,8,8,8,6,7],[],[]),
  ([6,6,8,8,8,8,6,8],[],[]),
  ([6,6,8,8,8,8,7,7],[],[]),
  ([6,6,8,8,8,8,7,8],[],[]),
  ([6,6,8,8,8,8,8,7],[],[]),
  ([6,6,8,8,8,8,8,8],[],[]),
  ([6,7,6,7,6,7,6,7],[],[]),
  ([6,7,6,7,6,7,6,8],[],[]),
  ([6,7,6,7,6,7,7,7],[],[])]

private theorem k8_1330_0 : Single.inspectRequests (items8_1330.drop 0) [
  0x9d412500000000009d4125793526,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x39,
  0x0] = true := by decide +kernel

private theorem k8_1330_8 : Single.inspectRequests (items8_1330.drop 8) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1330_16 : Single.inspectRequests (items8_1330.drop 16) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1330_24 : Single.inspectRequests (items8_1330.drop 24) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1330_32 : Single.inspectRequests (items8_1330.drop 32) [
  0x2529510000002529000000002500002529262a5155,
  0x0,
  0x9d0081000000813539] = true := by decide +kernel

theorem solved8_1330 : Checked items8_1330 :=
  Single.advanceRequests k8_1330_0 (
  Single.advanceRequests k8_1330_8 (
  Single.advanceRequests k8_1330_16 (
  Single.advanceRequests k8_1330_24 (
  Single.advanceRequests k8_1330_32 (
  Single.stop)))))
end DFlat.Flat

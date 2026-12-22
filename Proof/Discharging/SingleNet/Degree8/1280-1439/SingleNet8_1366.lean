import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_1366 : Items := [
  ([6,7,6,8,6,7,8,7],[],[]),
  ([6,7,6,8,6,7,8,8],[],[]),
  ([6,7,6,8,6,8,6,8],[],[]),
  ([6,7,6,8,6,8,7,7],[],[]),
  ([6,7,6,8,6,8,7,8],[],[]),
  ([6,7,6,8,6,8,8,7],[],[]),
  ([6,7,6,8,6,8,8,8],[],[]),
  ([6,7,6,8,7,6,7,7],[],[]),
  ([6,7,6,8,7,6,7,8],[],[]),
  ([6,7,6,8,7,6,8,7],[],[]),
  ([6,7,6,8,7,6,8,8],[],[]),
  ([6,7,6,8,7,7,6,8],[],[]),
  ([6,7,6,8,7,7,7,7],[],[]),
  ([6,7,6,8,7,7,7,8],[],[]),
  ([6,7,6,8,7,7,8,7],[],[]),
  ([6,7,6,8,7,7,8,8],[],[]),
  ([6,7,6,8,7,8,6,8],[],[]),
  ([6,7,6,8,7,8,7,7],[],[]),
  ([6,7,6,8,7,8,7,8],[],[]),
  ([6,7,6,8,7,8,8,7],[],[]),
  ([6,7,6,8,7,8,8,8],[],[]),
  ([6,7,6,8,8,6,7,7],[],[]),
  ([6,7,6,8,8,6,7,8],[],[]),
  ([6,7,6,8,8,6,8,7],[],[]),
  ([6,7,6,8,8,6,8,8],[],[]),
  ([6,7,6,8,8,7,6,8],[],[]),
  ([6,7,6,8,8,7,7,7],[],[]),
  ([6,7,6,8,8,7,7,8],[],[]),
  ([6,7,6,8,8,7,8,7],[],[]),
  ([6,7,6,8,8,7,8,8],[],[]),
  ([6,7,6,8,8,8,6,8],[],[]),
  ([6,7,6,8,8,8,7,7],[],[]),
  ([6,7,6,8,8,8,7,8],[],[]),
  ([6,7,6,8,8,8,8,7],[],[]),
  ([6,7,6,8,8,8,8,8],[],[]),
  ([6,7,7,6,7,7,6,8],[],[]),
  ([6,7,7,6,7,7,7,7],[],[]),
  ([6,7,7,6,7,7,7,8],[],[]),
  ([6,7,7,6,7,7,8,7],[],[]),
  ([6,7,7,6,7,7,8,8],[],[])]

private theorem k8_1366_0 : Single.inspectRequests (items8_1366.drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x7935] = true := by decide +kernel

private theorem k8_1366_8 : Single.inspectRequests (items8_1366.drop 8) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1366_16 : Single.inspectRequests (items8_1366.drop 16) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1366_24 : Single.inspectRequests (items8_1366.drop 24) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1366_32 : Single.inspectRequests (items8_1366.drop 32) [
  0x0,
  0x0,
  0x0,
  0x61250000002d2551,
  0x3d00350000359d00003d0000319d750000009d310000317539,
  0x35,
  0x41,
  0x0] = true := by decide +kernel

theorem solved8_1366 : Checked items8_1366 :=
  Single.advanceRequests k8_1366_0 (
  Single.advanceRequests k8_1366_8 (
  Single.advanceRequests k8_1366_16 (
  Single.advanceRequests k8_1366_24 (
  Single.advanceRequests k8_1366_32 (
  Single.stop)))))
end DFlat.Flat

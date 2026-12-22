import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_1429 : Items := [
  ([6,8,6,8,8,8,7,7],[],[]),
  ([6,8,6,8,8,8,7,8],[],[]),
  ([6,8,6,8,8,8,8,7],[],[]),
  ([6,8,6,8,8,8,8,8],[],[]),
  ([6,8,7,6,8,7,7,7],[],[]),
  ([6,8,7,6,8,7,7,8],[],[]),
  ([6,8,7,6,8,7,8,7],[],[]),
  ([6,8,7,6,8,7,8,8],[],[]),
  ([6,8,7,6,8,8,7,7],[],[]),
  ([6,8,7,6,8,8,7,8],[],[]),
  ([6,8,7,6,8,8,8,7],[],[]),
  ([6,8,7,6,8,8,8,8],[],[]),
  ([6,8,7,7,6,8,7,7],[],[]),
  ([6,8,7,7,6,8,7,8],[],[]),
  ([6,8,7,7,6,8,8,7],[],[]),
  ([6,8,7,7,6,8,8,8],[],[]),
  ([6,8,7,7,7,6,8,8],[],[]),
  ([6,8,7,7,7,7,7,7],[],[]),
  ([6,8,7,7,7,7,7,8],[],[]),
  ([6,8,7,7,7,7,8,7],[],[]),
  ([6,8,7,7,7,7,8,8],[],[]),
  ([6,8,7,7,7,8,7,7],[],[]),
  ([6,8,7,7,7,8,7,8],[],[]),
  ([6,8,7,7,7,8,8,7],[],[]),
  ([6,8,7,7,7,8,8,8],[],[]),
  ([6,8,7,7,8,6,8,8],[],[]),
  ([6,8,7,7,8,7,7,7],[],[]),
  ([6,8,7,7,8,7,7,8],[],[]),
  ([6,8,7,7,8,7,8,7],[],[]),
  ([6,8,7,7,8,7,8,8],[],[]),
  ([6,8,7,7,8,8,7,7],[],[]),
  ([6,8,7,7,8,8,7,8],[],[]),
  ([6,8,7,7,8,8,8,7],[],[]),
  ([6,8,7,7,8,8,8,8],[],[]),
  ([6,8,7,8,6,8,7,8],[],[]),
  ([6,8,7,8,6,8,8,7],[],[]),
  ([6,8,7,8,6,8,8,8],[],[])]

private theorem k8_1429_0 : Single.inspectRequests (items8_1429.drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1429_8 : Single.inspectRequests (items8_1429.drop 8) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1429_16 : Single.inspectRequests (items8_1429.drop 16) [
  0x0,
  0x75,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1429_24 : Single.inspectRequests (items8_1429.drop 24) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1429_32 : Single.inspectRequests (items8_1429.drop 32) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem solved8_1429 : Checked items8_1429 :=
  Single.advanceRequests k8_1429_0 (
  Single.advanceRequests k8_1429_8 (
  Single.advanceRequests k8_1429_16 (
  Single.advanceRequests k8_1429_24 (
  Single.advanceRequests k8_1429_32 (
  Single.stop)))))
end DFlat.Flat

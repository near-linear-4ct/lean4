import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_1361 : Items := [
  ([6,7,6,7,6,7,7,8],[],[]),
  ([6,7,6,7,6,7,8,7],[],[]),
  ([6,7,6,7,6,7,8,8],[],[]),
  ([6,7,6,7,6,8,6,8],[],[]),
  ([6,7,6,7,6,8,7,7],[],[]),
  ([6,7,6,7,6,8,7,8],[],[]),
  ([6,7,6,7,6,8,8,7],[],[]),
  ([6,7,6,7,6,8,8,8],[],[]),
  ([6,7,6,7,7,6,7,7],[],[]),
  ([6,7,6,7,7,6,7,8],[],[]),
  ([6,7,6,7,7,6,8,7],[],[]),
  ([6,7,6,7,7,6,8,8],[],[]),
  ([6,7,6,7,7,7,6,8],[],[]),
  ([6,7,6,7,7,7,7,7],[],[]),
  ([6,7,6,7,7,7,7,8],[],[]),
  ([6,7,6,7,7,7,8,7],[],[]),
  ([6,7,6,7,7,7,8,8],[],[]),
  ([6,7,6,7,7,8,6,8],[],[]),
  ([6,7,6,7,7,8,7,7],[],[]),
  ([6,7,6,7,7,8,7,8],[],[]),
  ([6,7,6,7,7,8,8,7],[],[]),
  ([6,7,6,7,7,8,8,8],[],[]),
  ([6,7,6,7,8,6,7,7],[],[]),
  ([6,7,6,7,8,6,7,8],[],[]),
  ([6,7,6,7,8,6,8,7],[],[]),
  ([6,7,6,7,8,6,8,8],[],[]),
  ([6,7,6,7,8,7,6,8],[],[]),
  ([6,7,6,7,8,7,7,7],[],[]),
  ([6,7,6,7,8,7,7,8],[],[]),
  ([6,7,6,7,8,7,8,7],[],[]),
  ([6,7,6,7,8,7,8,8],[],[]),
  ([6,7,6,7,8,8,6,8],[],[]),
  ([6,7,6,7,8,8,7,7],[],[]),
  ([6,7,6,7,8,8,7,8],[],[]),
  ([6,7,6,7,8,8,8,7],[],[]),
  ([6,7,6,7,8,8,8,8],[],[]),
  ([6,7,6,8,6,7,6,8],[],[]),
  ([6,7,6,8,6,7,7,7],[],[]),
  ([6,7,6,8,6,7,7,8],[],[])]

private theorem k8_1361_0 : Single.inspectRequests (items8_1361.drop 0) [
  0x0,
  0x35,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1361_8 : Single.inspectRequests (items8_1361.drop 8) [
  0x793500000031350000008d35792d0000790000008d79350000008d7900008d0000390000398d79352d69,
  0x8d39,
  0x9d41,
  0x0,
  0x31,
  0x3d000069003581,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1361_16 : Single.inspectRequests (items8_1361.drop 16) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x692d,
  0x0] = true := by decide +kernel

private theorem k8_1361_24 : Single.inspectRequests (items8_1361.drop 24) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1361_32 : Single.inspectRequests (items8_1361.drop 32) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x39,
  0x0] = true := by decide +kernel

theorem solved8_1361 : Checked items8_1361 :=
  Single.advanceRequests k8_1361_0 (
  Single.advanceRequests k8_1361_8 (
  Single.advanceRequests k8_1361_16 (
  Single.advanceRequests k8_1361_24 (
  Single.advanceRequests k8_1361_32 (
  Single.stop)))))
end DFlat.Flat

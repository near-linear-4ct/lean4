import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_1057 : Items := [
  ([5,8,8,7,8,6,7,6],[],[]),
  ([5,8,8,7,8,6,7,7],[],[]),
  ([5,8,8,7,8,6,7,8],[],[]),
  ([5,8,8,7,8,6,8,6],[],[]),
  ([5,8,8,7,8,6,8,7],[],[]),
  ([5,8,8,7,8,6,8,8],[],[]),
  ([5,8,8,7,8,7,6,6],[],[]),
  ([5,8,8,7,8,7,6,7],[],[]),
  ([5,8,8,7,8,7,6,8],[],[]),
  ([5,8,8,7,8,7,7,6],[],[]),
  ([5,8,8,7,8,7,7,7],[],[]),
  ([5,8,8,7,8,7,7,8],[],[]),
  ([5,8,8,7,8,7,8,6],[],[]),
  ([5,8,8,7,8,7,8,7],[],[]),
  ([5,8,8,7,8,7,8,8],[],[]),
  ([5,8,8,7,8,8,6,6],[],[]),
  ([5,8,8,7,8,8,6,7],[],[]),
  ([5,8,8,7,8,8,6,8],[],[]),
  ([5,8,8,7,8,8,7,6],[],[]),
  ([5,8,8,7,8,8,7,7],[],[]),
  ([5,8,8,7,8,8,7,8],[],[]),
  ([5,8,8,7,8,8,8,6],[],[]),
  ([5,8,8,7,8,8,8,7],[],[]),
  ([5,8,8,7,8,8,8,8],[],[]),
  ([5,8,8,8,5,8,8,8],[],[])]

private theorem k8_1057_0 : Single.inspectRequests (items8_1057.drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1057_8 : Single.inspectRequests (items8_1057.drop 8) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1057_16 : Single.inspectRequests (items8_1057.drop 16) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1057_24 : Single.inspectRequests (items8_1057.drop 24) [
  0x0] = true := by decide +kernel

theorem solved8_1057 : Checked items8_1057 :=
  Single.advanceRequests k8_1057_0 (
  Single.advanceRequests k8_1057_8 (
  Single.advanceRequests k8_1057_16 (
  Single.advanceRequests k8_1057_24 (
  Single.stop))))
end DFlat.Flat

import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_1376 : Items := [
  ([6,7,7,6,7,8,6,8],[],[]),
  ([6,7,7,6,7,8,7,7],[],[]),
  ([6,7,7,6,7,8,7,8],[],[]),
  ([6,7,7,6,7,8,8,7],[],[]),
  ([6,7,7,6,7,8,8,8],[],[]),
  ([6,7,7,6,8,6,7,8],[],[]),
  ([6,7,7,6,8,6,8,7],[],[]),
  ([6,7,7,6,8,6,8,8],[],[]),
  ([6,7,7,6,8,7,6,8],[],[]),
  ([6,7,7,6,8,7,7,7],[],[]),
  ([6,7,7,6,8,7,7,8],[],[]),
  ([6,7,7,6,8,7,8,7],[],[]),
  ([6,7,7,6,8,7,8,8],[],[]),
  ([6,7,7,6,8,8,6,8],[],[]),
  ([6,7,7,6,8,8,7,7],[],[]),
  ([6,7,7,6,8,8,7,8],[],[]),
  ([6,7,7,6,8,8,8,7],[],[]),
  ([6,7,7,6,8,8,8,8],[],[]),
  ([6,7,7,7,6,7,7,7],[],[]),
  ([6,7,7,7,6,7,7,8],[],[]),
  ([6,7,7,7,6,7,8,7],[],[]),
  ([6,7,7,7,6,7,8,8],[],[]),
  ([6,7,7,7,6,8,6,8],[],[]),
  ([6,7,7,7,6,8,7,7],[],[]),
  ([6,7,7,7,6,8,7,8],[],[]),
  ([6,7,7,7,6,8,8,7],[],[]),
  ([6,7,7,7,6,8,8,8],[],[]),
  ([6,7,7,7,7,6,7,8],[],[]),
  ([6,7,7,7,7,6,8,7],[],[]),
  ([6,7,7,7,7,6,8,8],[],[]),
  ([6,7,7,7,7,7,6,8],[],[]),
  ([6,7,7,7,7,7,7,7],[],[]),
  ([6,7,7,7,7,7,7,8],[],[]),
  ([6,7,7,7,7,7,8,7],[],[]),
  ([6,7,7,7,7,7,8,8],[],[]),
  ([6,7,7,7,7,8,6,8],[],[])]

private theorem k8_1376_0 : Single.inspectRequests (items8_1376.drop 0) [
  0x0,
  0x31,
  0x0,
  0x31,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1376_8 : Single.inspectRequests (items8_1376.drop 8) [
  0x0,
  0x3d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1376_16 : Single.inspectRequests (items8_1376.drop 16) [
  0x0,
  0x0,
  0x8100390000396d00008100395100009d00810000350000003551253929,
  0x29,
  0x6d0051000000512529,
  0x29,
  0x0,
  0x29] = true := by decide +kernel

private theorem k8_1376_24 : Single.inspectRequests (items8_1376.drop 24) [
  0x0,
  0x29,
  0x0,
  0x790051002d,
  0x790051002d,
  0x2d,
  0x2d69,
  0x7981000051002d000051002d8169] = true := by decide +kernel

private theorem k8_1376_32 : Single.inspectRequests (items8_1376.drop 32) [
  0x69,
  0x69,
  0x0,
  0x0] = true := by decide +kernel

theorem solved8_1376 : Checked items8_1376 :=
  Single.advanceRequests k8_1376_0 (
  Single.advanceRequests k8_1376_8 (
  Single.advanceRequests k8_1376_16 (
  Single.advanceRequests k8_1376_24 (
  Single.advanceRequests k8_1376_32 (
  Single.stop)))))
end DFlat.Flat

import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_1485 : Items := [
  ([7,7,7,7,7,7,7,7],[],[]),
  ([7,7,7,7,7,7,7,8],[],[]),
  ([7,7,7,7,7,7,8,8],[],[]),
  ([7,7,7,7,7,8,7,8],[],[]),
  ([7,7,7,7,7,8,8,8],[],[]),
  ([7,7,7,7,8,7,7,8],[],[]),
  ([7,7,7,7,8,7,8,8],[],[]),
  ([7,7,7,7,8,8,7,8],[],[]),
  ([7,7,7,7,8,8,8,8],[],[]),
  ([7,7,7,8,7,7,7,8],[],[]),
  ([7,7,7,8,7,7,8,8],[],[]),
  ([7,7,7,8,7,8,7,8],[],[]),
  ([7,7,7,8,7,8,8,8],[],[]),
  ([7,7,7,8,8,7,7,8],[],[]),
  ([7,7,7,8,8,7,8,8],[],[]),
  ([7,7,7,8,8,8,7,8],[],[]),
  ([7,7,7,8,8,8,8,8],[],[]),
  ([7,7,8,7,7,8,7,8],[],[]),
  ([7,7,8,7,7,8,8,8],[],[]),
  ([7,7,8,7,8,7,8,8],[],[]),
  ([7,7,8,7,8,8,7,8],[],[]),
  ([7,7,8,7,8,8,8,8],[],[]),
  ([7,7,8,8,7,7,8,8],[],[]),
  ([7,7,8,8,7,8,7,8],[],[]),
  ([7,7,8,8,7,8,8,8],[],[]),
  ([7,7,8,8,8,7,8,8],[],[]),
  ([7,7,8,8,8,8,7,8],[],[]),
  ([7,7,8,8,8,8,8,8],[],[]),
  ([7,8,7,8,7,8,7,8],[],[]),
  ([7,8,7,8,7,8,8,8],[],[]),
  ([7,8,7,8,8,7,8,8],[],[]),
  ([7,8,7,8,8,8,8,8],[],[])]

private theorem k8_1485_0 : Single.inspectRequests (items8_1485.drop 0) [
  0x790000699100007500000051815d49,
  0x5d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1485_8 : Single.inspectRequests (items8_1485.drop 8) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1485_16 : Single.inspectRequests (items8_1485.drop 16) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1485_24 : Single.inspectRequests (items8_1485.drop 24) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem solved8_1485 : Checked items8_1485 :=
  Single.advanceRequests k8_1485_0 (
  Single.advanceRequests k8_1485_8 (
  Single.advanceRequests k8_1485_16 (
  Single.advanceRequests k8_1485_24 (
  Single.stop))))
end DFlat.Flat

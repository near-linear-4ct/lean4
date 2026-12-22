import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_1320 : Items := [
  ([6,6,8,6,8,6,7,7],[],[]),
  ([6,6,8,6,8,6,7,8],[],[]),
  ([6,6,8,6,8,6,8,7],[],[]),
  ([6,6,8,6,8,6,8,8],[],[]),
  ([6,6,8,6,8,7,6,7],[],[]),
  ([6,6,8,6,8,7,6,8],[],[]),
  ([6,6,8,6,8,7,7,7],[],[]),
  ([6,6,8,6,8,7,7,8],[],[]),
  ([6,6,8,6,8,7,8,7],[],[]),
  ([6,6,8,6,8,7,8,8],[],[]),
  ([6,6,8,6,8,8,6,7],[],[]),
  ([6,6,8,6,8,8,6,8],[],[]),
  ([6,6,8,6,8,8,7,7],[],[]),
  ([6,6,8,6,8,8,7,8],[],[]),
  ([6,6,8,6,8,8,8,7],[],[]),
  ([6,6,8,6,8,8,8,8],[],[]),
  ([6,6,8,7,6,6,8,7],[],[]),
  ([6,6,8,7,6,6,8,8],[],[]),
  ([6,6,8,7,6,7,6,7],unpack 4 45959775,[]),
  ([6,6,8,7,6,7,6,8],[],[]),
  ([6,6,8,7,6,7,7,7],[],[]),
  ([6,6,8,7,6,7,7,8],[],[]),
  ([6,6,8,7,6,7,8,7],[],[]),
  ([6,6,8,7,6,7,8,8],[],[]),
  ([6,6,8,7,6,8,6,7],[],[]),
  ([6,6,8,7,6,8,6,8],[],[]),
  ([6,6,8,7,6,8,7,7],[],[]),
  ([6,6,8,7,6,8,7,8],[],[]),
  ([6,6,8,7,6,8,8,7],[],[]),
  ([6,6,8,7,6,8,8,8],[],[]),
  ([6,6,8,7,7,6,7,7],[],[]),
  ([6,6,8,7,7,6,7,8],[],[]),
  ([6,6,8,7,7,6,8,7],[],[]),
  ([6,6,8,7,7,6,8,8],[],[]),
  ([6,6,8,7,7,7,6,7],[],[]),
  ([6,6,8,7,7,7,6,8],[],[])]

private theorem k8_1320_0 : Single.inspectRequests (items8_1320.drop 0) [
  0x9d412526,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1320_8 : Single.inspectRequests (items8_1320.drop 8) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1320_16 : Single.inspectRequests (items8_1320.drop 16) [
  0x6d3100009d00009d0000000000000046352536269d6d3141,
  0x31,
  0x6d2500000000a54145256d3126,
  0x0,
  0x3d009d00004181000000006d31260000310000006d31813539,
  0x0,
  0x3125269d41,
  0x0] = true := by decide +kernel

private theorem k8_1320_24 : Single.inspectRequests (items8_1320.drop 24) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x9d410000008d0000399d412526,
  0x0] = true := by decide +kernel

private theorem k8_1320_32 : Single.inspectRequests (items8_1320.drop 32) [
  0x0,
  0x0,
  0x35,
  0x0] = true := by decide +kernel

theorem solved8_1320 : Checked items8_1320 :=
  Single.advanceRequests k8_1320_0 (
  Single.advanceRequests k8_1320_8 (
  Single.advanceRequests k8_1320_16 (
  Single.advanceRequests k8_1320_24 (
  Single.advanceRequests k8_1320_32 (
  Single.stop)))))
end DFlat.Flat

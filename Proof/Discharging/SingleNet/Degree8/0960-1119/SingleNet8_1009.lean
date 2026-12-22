import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_1009 : Items := [
  ([5,8,7,7,6,6,6,8],unpack 4 85271175,[]),
  ([5,8,7,7,6,6,7,6],unpack 7 13557322053132935,[]),
  ([5,8,7,7,6,6,7,7],[],[]),
  ([5,8,7,7,6,6,7,8],[],[]),
  ([5,8,7,7,6,6,8,6],[],[]),
  ([5,8,7,7,6,6,8,7],[],[]),
  ([5,8,7,7,6,6,8,8],[],[]),
  ([5,8,7,7,6,7,6,6],unpack 7 13557411491283621,[]),
  ([5,8,7,7,6,7,6,7],[],[]),
  ([5,8,7,7,6,7,6,8],[],[]),
  ([5,8,7,7,6,7,7,6],[],[]),
  ([5,8,7,7,6,7,7,7],[],[]),
  ([5,8,7,7,6,7,7,8],[],[]),
  ([5,8,7,7,6,7,8,6],[],[]),
  ([5,8,7,7,6,7,8,7],[],[]),
  ([5,8,7,7,6,7,8,8],[],[]),
  ([5,8,7,7,6,8,6,6],unpack 3 197285,[]),
  ([5,8,7,7,6,8,6,7],[],[]),
  ([5,8,7,7,6,8,6,8],[],[]),
  ([5,8,7,7,6,8,7,6],[],[]),
  ([5,8,7,7,6,8,7,7],[],[]),
  ([5,8,7,7,6,8,7,8],[],[]),
  ([5,8,7,7,6,8,8,6],[],[]),
  ([5,8,7,7,6,8,8,7],[],[]),
  ([5,8,7,7,6,8,8,8],[],[])]

private theorem k8_1009_0 : Single.inspectRequests (items8_1009.drop 0) [
  0xa5813935,
  0x6d310000002d0000766d3135000000a699250000766d3100006d007500a6990000a581390000a581392da699250000a69925000000a53981a69925766d31354136,
  0x8d00813500000000006d313536000000820000006d310000006d318235368d39,
  0x39,
  0x6d31354136,
  0x41,
  0x0,
  0x6d9942000000310000316d9aa599413e0000a642990000310000316da599413d] = true := by decide +kernel

private theorem k8_1009_8 : Single.inspectRequests (items8_1009.drop 8) [
  0x0,
  0x0,
  0x35000035810000003d00913500009900003d0099358141,
  0x810039,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1009_16 : Single.inspectRequests (items8_1009.drop 16) [
  0xa599413e0000a599413d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1009_24 : Single.inspectRequests (items8_1009.drop 24) [
  0x0] = true := by decide +kernel

theorem solved8_1009 : Checked items8_1009 :=
  Single.advanceRequests k8_1009_0 (
  Single.advanceRequests k8_1009_8 (
  Single.advanceRequests k8_1009_16 (
  Single.advanceRequests k8_1009_24 (
  Single.stop))))
end DFlat.Flat

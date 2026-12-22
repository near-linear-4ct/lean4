import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_1310 : Items := [
  ([6,6,7,8,8,7,7,8],[],[]),
  ([6,6,7,8,8,7,8,7],[],[]),
  ([6,6,7,8,8,7,8,8],[],[]),
  ([6,6,7,8,8,8,6,7],[],[]),
  ([6,6,7,8,8,8,6,8],[],[]),
  ([6,6,7,8,8,8,7,7],[],[]),
  ([6,6,7,8,8,8,7,8],[],[]),
  ([6,6,7,8,8,8,8,7],[],[]),
  ([6,6,7,8,8,8,8,8],[],[]),
  ([6,6,8,6,6,8,6,7],unpack 9 1893967613642688776799,[]),
  ([6,6,8,6,6,8,6,8],[],[]),
  ([6,6,8,6,6,8,7,7],[],[]),
  ([6,6,8,6,6,8,7,8],[],[]),
  ([6,6,8,6,6,8,8,7],[],[]),
  ([6,6,8,6,6,8,8,8],[],[]),
  ([6,6,8,6,7,6,7,7],[],[]),
  ([6,6,8,6,7,6,7,8],[],[]),
  ([6,6,8,6,7,6,8,7],[],[]),
  ([6,6,8,6,7,6,8,8],[],[]),
  ([6,6,8,6,7,7,6,7],[],[]),
  ([6,6,8,6,7,7,6,8],[],[]),
  ([6,6,8,6,7,7,7,7],[],[]),
  ([6,6,8,6,7,7,7,8],[],[]),
  ([6,6,8,6,7,7,8,7],[],[]),
  ([6,6,8,6,7,7,8,8],[],[]),
  ([6,6,8,6,7,8,6,7],[],[]),
  ([6,6,8,6,7,8,6,8],[],[]),
  ([6,6,8,6,7,8,7,7],[],[]),
  ([6,6,8,6,7,8,7,8],[],[]),
  ([6,6,8,6,7,8,8,7],[],[]),
  ([6,6,8,6,7,8,8,8],[],[])]

private theorem k8_1310_0 : Single.inspectRequests (items8_1310.drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1310_8 : Single.inspectRequests (items8_1310.drop 8) [
  0x0,
  0xa651464100003da5414531253226,
  0x0,
  0x9d4131253226,
  0x0,
  0x41,
  0x0,
  0x9d41000045000039008d0000008d399d412526] = true := by decide +kernel

private theorem k8_1310_16 : Single.inspectRequests (items8_1310.drop 16) [
  0x0,
  0x0,
  0x0,
  0x310000317500000039008531000039000000853931752526,
  0x752526,
  0x41009d00009d750000000075252639,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1310_24 : Single.inspectRequests (items8_1310.drop 24) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem solved8_1310 : Checked items8_1310 :=
  Single.advanceRequests k8_1310_0 (
  Single.advanceRequests k8_1310_8 (
  Single.advanceRequests k8_1310_16 (
  Single.advanceRequests k8_1310_24 (
  Single.stop))))
end DFlat.Flat

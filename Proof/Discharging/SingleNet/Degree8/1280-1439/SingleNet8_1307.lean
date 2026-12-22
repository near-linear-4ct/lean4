import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_1307 : Items := [
  ([6,6,7,8,6,7,7,7],[],[]),
  ([6,6,7,8,6,7,7,8],[],[]),
  ([6,6,7,8,6,7,8,7],[],[]),
  ([6,6,7,8,6,7,8,8],[],[]),
  ([6,6,7,8,6,8,6,7],[],[]),
  ([6,6,7,8,6,8,6,8],[],[]),
  ([6,6,7,8,6,8,7,7],[],[]),
  ([6,6,7,8,6,8,7,8],[],[]),
  ([6,6,7,8,6,8,8,7],[],[]),
  ([6,6,7,8,6,8,8,8],[],[]),
  ([6,6,7,8,7,6,6,8],[],[]),
  ([6,6,7,8,7,6,7,7],[],[]),
  ([6,6,7,8,7,6,7,8],[],[]),
  ([6,6,7,8,7,6,8,7],[],[]),
  ([6,6,7,8,7,6,8,8],[],[]),
  ([6,6,7,8,7,7,6,7],[],[]),
  ([6,6,7,8,7,7,6,8],[],[]),
  ([6,6,7,8,7,7,7,7],[],[]),
  ([6,6,7,8,7,7,7,8],[],[]),
  ([6,6,7,8,7,7,8,7],[],[]),
  ([6,6,7,8,7,7,8,8],[],[]),
  ([6,6,7,8,7,8,6,7],[],[]),
  ([6,6,7,8,7,8,6,8],[],[]),
  ([6,6,7,8,7,8,7,7],[],[]),
  ([6,6,7,8,7,8,7,8],[],[]),
  ([6,6,7,8,7,8,8,7],[],[]),
  ([6,6,7,8,7,8,8,8],[],[]),
  ([6,6,7,8,8,6,6,8],[],[]),
  ([6,6,7,8,8,6,7,7],[],[]),
  ([6,6,7,8,8,6,7,8],[],[]),
  ([6,6,7,8,8,6,8,7],[],[]),
  ([6,6,7,8,8,6,8,8],[],[]),
  ([6,6,7,8,8,7,6,7],[],[]),
  ([6,6,7,8,8,7,6,8],[],[]),
  ([6,6,7,8,8,7,7,7],[],[])]

private theorem k8_1307_0 : Single.inspectRequests (items8_1307.drop 0) [
  0x3d009d000029810000350000003526000000008135265d2939,
  0x0,
  0x5d264129,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1307_8 : Single.inspectRequests (items8_1307.drop 8) [
  0x0,
  0x0,
  0x793500005d000079000000000000005239253a26795d3529,
  0x5d00512500000051250000005d005125793500000000009d4125000000009d4125000000009d4125793526000000520000005279350000009d410000009d4152000000009d41520000009d410000009d4152793525265d29,
  0x3525265d29,
  0x5d264129,
  0x0,
  0x5d29] = true := by decide +kernel

private theorem k8_1307_16 : Single.inspectRequests (items8_1307.drop 16) [
  0x0,
  0x41009d0039,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1307_24 : Single.inspectRequests (items8_1307.drop 24) [
  0x0,
  0x0,
  0x0,
  0x29,
  0x5225265d29,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1307_32 : Single.inspectRequests (items8_1307.drop 32) [
  0x5d29,
  0x0,
  0x3d] = true := by decide +kernel

theorem solved8_1307 : Checked items8_1307 :=
  Single.advanceRequests k8_1307_0 (
  Single.advanceRequests k8_1307_8 (
  Single.advanceRequests k8_1307_16 (
  Single.advanceRequests k8_1307_24 (
  Single.advanceRequests k8_1307_32 (
  Single.stop)))))
end DFlat.Flat

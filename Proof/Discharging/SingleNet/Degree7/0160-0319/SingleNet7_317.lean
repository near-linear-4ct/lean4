import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items7_317 : Items := [
  ([6,8,6,8,8,8,7],[],[]),
  ([6,8,6,8,8,8,8],[],[]),
  ([6,8,7,6,8,7,7],[],[]),
  ([6,8,7,6,8,7,8],[],[]),
  ([6,8,7,6,8,8,7],[],[]),
  ([6,8,7,6,8,8,8],[],[]),
  ([6,8,7,7,6,8,8],[],[]),
  ([6,8,7,7,7,7,7],[],[]),
  ([6,8,7,7,7,7,8],[],[]),
  ([6,8,7,7,7,8,7],[],[]),
  ([6,8,7,7,7,8,8],[],[]),
  ([6,8,7,7,8,7,7],[],[]),
  ([6,8,7,7,8,7,8],[],[]),
  ([6,8,7,7,8,8,7],[],[]),
  ([6,8,7,7,8,8,8],[],[]),
  ([6,8,7,8,6,8,8],[],[]),
  ([6,8,7,8,7,7,7],[],[]),
  ([6,8,7,8,7,7,8],[],[]),
  ([6,8,7,8,7,8,7],[],[]),
  ([6,8,7,8,7,8,8],[],[]),
  ([6,8,7,8,8,7,7],[],[]),
  ([6,8,7,8,8,7,8],[],[]),
  ([6,8,7,8,8,8,7],[],[]),
  ([6,8,7,8,8,8,8],[],[]),
  ([6,8,8,6,8,8,7],[],[]),
  ([6,8,8,6,8,8,8],[],[]),
  ([6,8,8,7,7,7,7],[],[]),
  ([6,8,8,7,7,7,8],[],[]),
  ([6,8,8,7,7,8,7],[],[]),
  ([6,8,8,7,7,8,8],[],[]),
  ([6,8,8,7,8,7,7],[],[]),
  ([6,8,8,7,8,7,8],[],[]),
  ([6,8,8,7,8,8,7],[],[]),
  ([6,8,8,7,8,8,8],[],[])]

private theorem k7_317_0 : Single.inspectRequests (items7_317.drop 0) [
  0x0,
  0x0,
  0x59000000895929,
  0x0,
  0x39000000395929,
  0x0,
  0x0,
  0x89003500000039008965002d6d] = true := by decide +kernel

private theorem k7_317_8 : Single.inspectRequests (items7_317.drop 8) [
  0x2d,
  0x39,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k7_317_16 : Single.inspectRequests (items7_317.drop 16) [
  0x35,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k7_317_24 : Single.inspectRequests (items7_317.drop 24) [
  0x0,
  0x0,
  0x3500890031,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k7_317_32 : Single.inspectRequests (items7_317.drop 32) [
  0x0,
  0x0] = true := by decide +kernel

theorem solved7_317 : Checked items7_317 :=
  Single.advanceRequests k7_317_0 (
  Single.advanceRequests k7_317_8 (
  Single.advanceRequests k7_317_16 (
  Single.advanceRequests k7_317_24 (
  Single.advanceRequests k7_317_32 (
  Single.stop)))))
end DFlat.Flat

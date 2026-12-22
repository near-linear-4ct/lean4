import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_282 : Items := [
  ([5,5,8,8,8,7,8,7],[],[]),
  ([5,5,8,8,8,7,8,8],[],[]),
  ([5,5,8,8,8,8,5,6],unpack 3 84575,[]),
  ([5,5,8,8,8,8,5,7],[],[]),
  ([5,5,8,8,8,8,5,8],[],[]),
  ([5,5,8,8,8,8,6,6],[],[]),
  ([5,5,8,8,8,8,6,7],[],[]),
  ([5,5,8,8,8,8,6,8],[],[]),
  ([5,5,8,8,8,8,7,6],[],[]),
  ([5,5,8,8,8,8,7,7],[],[]),
  ([5,5,8,8,8,8,7,8],[],[]),
  ([5,5,8,8,8,8,8,6],[],[]),
  ([5,5,8,8,8,8,8,7],[],[]),
  ([5,5,8,8,8,8,8,8],[],[])]

private theorem k8_282_0 : Single.inspectRequests (items8_282.drop 0) [
  0x0,
  0x0,
  0xa54125,
  0x0,
  0x0,
  0x3d,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_282_8 : Single.inspectRequests (items8_282.drop 8) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem solved8_282 : Checked items8_282 :=
  Single.advanceRequests k8_282_0 (
  Single.advanceRequests k8_282_8 (
  Single.stop))
end DFlat.Flat

import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_803 : Items := [
  ([5,7,7,8,6,6,7,8],[],[]),
  ([5,7,7,8,6,6,8,6],unpack 7 13557322053132935,[]),
  ([5,7,7,8,6,6,8,7],[],[]),
  ([5,7,7,8,6,6,8,8],[],[]),
  ([5,7,7,8,6,7,5,8],[],[]),
  ([5,7,7,8,6,7,6,6],unpack 26 37525177150002892730580456421345527721665989124032082930072641798821,[]),
  ([5,7,7,8,6,7,6,7],[],[]),
  ([5,7,7,8,6,7,6,8],[],[]),
  ([5,7,7,8,6,7,7,6],[],[]),
  ([5,7,7,8,6,7,7,7],[],[]),
  ([5,7,7,8,6,7,7,8],[],[]),
  ([5,7,7,8,6,7,8,6],[],[]),
  ([5,7,7,8,6,7,8,7],[],[]),
  ([5,7,7,8,6,7,8,8],[],[]),
  ([5,7,7,8,6,8,5,8],[],[]),
  ([5,7,7,8,6,8,6,6],unpack 3 197285,[]),
  ([5,7,7,8,6,8,6,7],[],[]),
  ([5,7,7,8,6,8,6,8],[],[]),
  ([5,7,7,8,6,8,7,6],[],[]),
  ([5,7,7,8,6,8,7,7],[],[]),
  ([5,7,7,8,6,8,7,8],[],[]),
  ([5,7,7,8,6,8,8,6],[],[]),
  ([5,7,7,8,6,8,8,7],[],[]),
  ([5,7,7,8,6,8,8,8],[],[])]

private theorem k8_803_0 : Single.inspectRequests (items8_803.drop 0) [
  0x39,
  0x290000a53981a69925353641,
  0x41,
  0x0,
  0x3d,
  0xa72599423e00000000290000aa8e39a98d259aa5993e410000a64299000029000000512925a89aa599413d,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_803_8 : Single.inspectRequests (items8_803.drop 8) [
  0x35000035810000003d00913500009900003d0099358141,
  0x810039,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa5993e410000a599413d] = true := by decide +kernel

private theorem k8_803_16 : Single.inspectRequests (items8_803.drop 16) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem solved8_803 : Checked items8_803 :=
  Single.advanceRequests k8_803_0 (
  Single.advanceRequests k8_803_8 (
  Single.advanceRequests k8_803_16 (
  Single.stop)))
end DFlat.Flat

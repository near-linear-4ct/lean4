import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_807 : Items := [
  ([5,7,7,8,8,5,7,8],[],[]),
  ([5,7,7,8,8,5,8,6],[],[]),
  ([5,7,7,8,8,5,8,7],[],[]),
  ([5,7,7,8,8,5,8,8],[],[]),
  ([5,7,7,8,8,6,5,8],[],[]),
  ([5,7,7,8,8,6,6,6],unpack 32 733611704209477300223633617792431072024510236856941761151813234188524388243276117649,[]),
  ([5,7,7,8,8,6,6,7],[],[]),
  ([5,7,7,8,8,6,6,8],[],[]),
  ([5,7,7,8,8,6,7,6],[],[]),
  ([5,7,7,8,8,6,7,7],[],[]),
  ([5,7,7,8,8,6,7,8],[],[]),
  ([5,7,7,8,8,6,8,6],[],[]),
  ([5,7,7,8,8,6,8,7],[],[]),
  ([5,7,7,8,8,6,8,8],[],[]),
  ([5,7,7,8,8,7,5,8],[],[]),
  ([5,7,7,8,8,7,6,6],unpack 3 197285,[]),
  ([5,7,7,8,8,7,6,7],[],[]),
  ([5,7,7,8,8,7,6,8],[],[]),
  ([5,7,7,8,8,7,7,6],[],[]),
  ([5,7,7,8,8,7,7,7],[],[]),
  ([5,7,7,8,8,7,7,8],[],[]),
  ([5,7,7,8,8,7,8,6],[],[]),
  ([5,7,7,8,8,7,8,7],[],[]),
  ([5,7,7,8,8,7,8,8],[],[]),
  ([5,7,7,8,8,8,5,8],[],[]),
  ([5,7,7,8,8,8,6,6],[],[]),
  ([5,7,7,8,8,8,6,7],[],[]),
  ([5,7,7,8,8,8,6,8],[],[]),
  ([5,7,7,8,8,8,7,6],[],[]),
  ([5,7,7,8,8,8,7,7],[],[]),
  ([5,7,7,8,8,8,7,8],[],[]),
  ([5,7,7,8,8,8,8,6],[],[]),
  ([5,7,7,8,8,8,8,7],[],[]),
  ([5,7,7,8,8,8,8,8],[],[])]

private theorem k8_807_0 : Single.inspectRequests (items8_807.drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x39,
  0xa899428d3e39000000a9998ea58d393d0000a6993e000000a7258d3aa6993d000000a6992500ab9aa6998d3e00000029aa258ea58da6993d3941,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_807_8 : Single.inspectRequests (items8_807.drop 8) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa59985393e410000a59941000000a5994185393d] = true := by decide +kernel

private theorem k8_807_16 : Single.inspectRequests (items8_807.drop 16) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_807_24 : Single.inspectRequests (items8_807.drop 24) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_807_32 : Single.inspectRequests (items8_807.drop 32) [
  0x0,
  0x0] = true := by decide +kernel

theorem solved8_807 : Checked items8_807 :=
  Single.advanceRequests k8_807_0 (
  Single.advanceRequests k8_807_8 (
  Single.advanceRequests k8_807_16 (
  Single.advanceRequests k8_807_24 (
  Single.advanceRequests k8_807_32 (
  Single.stop)))))
end DFlat.Flat

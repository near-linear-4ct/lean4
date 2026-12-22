import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_600 : Items := [
  ([5,6,8,8,8,5,7,6],unpack 6 26479144573535,[]),
  ([5,6,8,8,8,5,7,7],unpack 5 49032803935,[]),
  ([5,6,8,8,8,5,7,8],[],[]),
  ([5,6,8,8,8,5,8,6],[],[]),
  ([5,6,8,8,8,5,8,7],[],[]),
  ([5,6,8,8,8,5,8,8],[],[]),
  ([5,6,8,8,8,6,5,7],unpack 8 2797340031316206175,[]),
  ([5,6,8,8,8,6,5,8],[],[]),
  ([5,6,8,8,8,6,6,6],unpack 29 5022408698868650167383296658283448094641406535746242343074771694084271453841,[]),
  ([5,6,8,8,8,6,6,7],unpack 4 93140625,[]),
  ([5,6,8,8,8,6,6,8],[],[]),
  ([5,6,8,8,8,6,7,6],[],[]),
  ([5,6,8,8,8,6,7,7],[],[]),
  ([5,6,8,8,8,6,7,8],[],[]),
  ([5,6,8,8,8,6,8,6],[],[]),
  ([5,6,8,8,8,6,8,7],[],[]),
  ([5,6,8,8,8,6,8,8],[],[]),
  ([5,6,8,8,8,7,5,7],[],[]),
  ([5,6,8,8,8,7,5,8],[],[]),
  ([5,6,8,8,8,7,6,6],unpack 5 45006266975,[]),
  ([5,6,8,8,8,7,6,7],[],[]),
  ([5,6,8,8,8,7,6,8],[],[]),
  ([5,6,8,8,8,7,7,6],[],[]),
  ([5,6,8,8,8,7,7,7],[],[]),
  ([5,6,8,8,8,7,7,8],[],[]),
  ([5,6,8,8,8,7,8,6],[],[]),
  ([5,6,8,8,8,7,8,7],[],[]),
  ([5,6,8,8,8,7,8,8],[],[]),
  ([5,6,8,8,8,8,5,7],[],[]),
  ([5,6,8,8,8,8,5,8],[],[]),
  ([5,6,8,8,8,8,6,6],[],[]),
  ([5,6,8,8,8,8,6,7],[],[]),
  ([5,6,8,8,8,8,6,8],[],[]),
  ([5,6,8,8,8,8,7,6],[],[]),
  ([5,6,8,8,8,8,7,7],[],[]),
  ([5,6,8,8,8,8,7,8],[],[]),
  ([5,6,8,8,8,8,8,6],[],[]),
  ([5,6,8,8,8,8,8,7],[],[]),
  ([5,6,8,8,8,8,8,8],[],[])]

private theorem k8_600_0 : Single.inspectRequests (items8_600.drop 0) [
  0xa551a6992541,
  0x3d00009d000099a5913d4125,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa63da5413925,
  0x4125] = true := by decide +kernel

private theorem k8_600_8 : Single.inspectRequests (items8_600.drop 8) [
  0xa6998d393e00a6990000a6998ea58d393d41000000a9423e3900aa393d00000000ab8d3a9a3e0000a699a78d3a3da8394125,
  0xa53d8d41393a25,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_600_16 : Single.inspectRequests (items8_600.drop 16) [
  0x0,
  0x39,
  0x39,
  0xa5852541393e000000008d2541000000a5254185393d,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_600_24 : Single.inspectRequests (items8_600.drop 24) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_600_32 : Single.inspectRequests (items8_600.drop 32) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem solved8_600 : Checked items8_600 :=
  Single.advanceRequests k8_600_0 (
  Single.advanceRequests k8_600_8 (
  Single.advanceRequests k8_600_16 (
  Single.advanceRequests k8_600_24 (
  Single.advanceRequests k8_600_32 (
  Single.stop)))))
end DFlat.Flat

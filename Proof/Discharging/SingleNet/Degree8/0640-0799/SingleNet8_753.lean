import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_753 : Items := [
  ([5,7,6,8,8,5,7,7],[],[]),
  ([5,7,6,8,8,5,7,8],[],[]),
  ([5,7,6,8,8,5,8,6],[],[]),
  ([5,7,6,8,8,5,8,7],[],[]),
  ([5,7,6,8,8,5,8,8],[],[]),
  ([5,7,6,8,8,6,5,8],[],[]),
  ([5,7,6,8,8,6,6,6],unpack 57 36449497162285180395934982101257641386688570481615232595662810698682743075356482160878414148227178884576473377951623934304027235487220509594890678384273,[]),
  ([5,7,6,8,8,6,6,7],unpack 4 93140625,[]),
  ([5,7,6,8,8,6,6,8],[],[]),
  ([5,7,6,8,8,6,7,6],[],[]),
  ([5,7,6,8,8,6,7,7],[],[]),
  ([5,7,6,8,8,6,7,8],[],[]),
  ([5,7,6,8,8,6,8,6],[],[]),
  ([5,7,6,8,8,6,8,7],[],[]),
  ([5,7,6,8,8,6,8,8],[],[]),
  ([5,7,6,8,8,7,5,8],[],[]),
  ([5,7,6,8,8,7,6,6],unpack 3 197285,[]),
  ([5,7,6,8,8,7,6,7],[],[]),
  ([5,7,6,8,8,7,6,8],[],[]),
  ([5,7,6,8,8,7,7,6],[],[]),
  ([5,7,6,8,8,7,7,7],[],[]),
  ([5,7,6,8,8,7,7,8],[],[]),
  ([5,7,6,8,8,7,8,6],[],[]),
  ([5,7,6,8,8,7,8,7],[],[]),
  ([5,7,6,8,8,7,8,8],[],[]),
  ([5,7,6,8,8,8,5,8],[],[]),
  ([5,7,6,8,8,8,6,6],[],[]),
  ([5,7,6,8,8,8,6,7],[],[]),
  ([5,7,6,8,8,8,6,8],[],[]),
  ([5,7,6,8,8,8,7,6],[],[]),
  ([5,7,6,8,8,8,7,7],[],[]),
  ([5,7,6,8,8,8,7,8],[],[]),
  ([5,7,6,8,8,8,8,6],[],[]),
  ([5,7,6,8,8,8,8,7],[],[]),
  ([5,7,6,8,8,8,8,8],[],[])]

private theorem k8_753_0 : Single.inspectRequests (items8_753.drop 0) [
  0x9d000000269d41000091000091000099000026919d413d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x3d39,
  0xaa99428d3e39000000a7998d3a0000ac998ea58d393d0000a6993e000000a89aa9258d3aa6993d00000000b08e259aa69900ae25af9aa6998d3e0000a89a2500a89aab81ad258ea58da6993d3941,
  0xa53d8d39] = true := by decide +kernel

private theorem k8_753_8 : Single.inspectRequests (items8_753.drop 8) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x39] = true := by decide +kernel

private theorem k8_753_16 : Single.inspectRequests (items8_753.drop 16) [
  0x390000008d00a59900a59985393e410000a599410000a599410000a5994185393d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_753_24 : Single.inspectRequests (items8_753.drop 24) [
  0x0,
  0x0,
  0x3d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_753_32 : Single.inspectRequests (items8_753.drop 32) [
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem solved8_753 : Checked items8_753 :=
  Single.advanceRequests k8_753_0 (
  Single.advanceRequests k8_753_8 (
  Single.advanceRequests k8_753_16 (
  Single.advanceRequests k8_753_24 (
  Single.advanceRequests k8_753_32 (
  Single.stop)))))
end DFlat.Flat

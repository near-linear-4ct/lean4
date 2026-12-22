import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_749 : Items := [
  ([5,7,6,8,6,6,7,7],unpack 28 8187063859642182943182854427773747636286621094873726899794346596580003453,[]),
  ([5,7,6,8,6,6,7,8],[],[]),
  ([5,7,6,8,6,6,8,6],unpack 15 64023027591391538138471018251534798461,[]),
  ([5,7,6,8,6,6,8,7],[],[]),
  ([5,7,6,8,6,6,8,8],[],[]),
  ([5,7,6,8,6,7,5,8],[],[]),
  ([5,7,6,8,6,7,6,6],unpack 73 651375361027526917167950207758488546969583549491316922952097044742544096524329574380520194404466339374730775416617860402948887379160348766981971601078188568667828267581280203345032323238938359441,[]),
  ([5,7,6,8,6,7,6,7],[],[]),
  ([5,7,6,8,6,7,6,8],[],[]),
  ([5,7,6,8,6,7,7,6],unpack 3 197285,[]),
  ([5,7,6,8,6,7,7,7],[],[]),
  ([5,7,6,8,6,7,7,8],[],[]),
  ([5,7,6,8,6,7,8,6],[],[]),
  ([5,7,6,8,6,7,8,7],[],[]),
  ([5,7,6,8,6,7,8,8],[],[]),
  ([5,7,6,8,6,8,5,8],[],[]),
  ([5,7,6,8,6,8,6,6],unpack 3 197285,[]),
  ([5,7,6,8,6,8,6,7],[],[]),
  ([5,7,6,8,6,8,6,8],[],[]),
  ([5,7,6,8,6,8,7,6],[],[]),
  ([5,7,6,8,6,8,7,7],[],[]),
  ([5,7,6,8,6,8,7,8],[],[]),
  ([5,7,6,8,6,8,8,6],[],[]),
  ([5,7,6,8,6,8,8,7],[],[]),
  ([5,7,6,8,6,8,8,8],[],[])]

private theorem k8_749_0 : Single.inspectRequests (items8_749.drop 0) [
  0x8d0000000000a53175913a8d00a7758135000000a87581000000000000aa716d6976318200a53175a681353600000000a87581820000009d41009100a531750000000000aa716d697631a975a6818235368d39,
  0x8d39,
  0xa89925423536000000a799250000a63981a7990000a5317500a63981a79925353641,
  0x9d41,
  0x0,
  0x3d41,
  0xac8da92599423e00000000ae8d39250000b18e39af8d000000003581850000000000b32d31716d69b08e39af8d259aa6993e41000000a58d253900a78da84299000000358d0000000035b285818ea58d3900000000358185ab8d0000000000b32d31716d69ad8ea58d3925aa9aa699413d,
  0x0] = true := by decide +kernel

private theorem k8_749_8 : Single.inspectRequests (items8_749.drop 8) [
  0x0,
  0x91350000003d3581000099000000393d00003d913500003d0099000000913da599358141,
  0x8100003539,
  0x0,
  0x3541,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_749_16 : Single.inspectRequests (items8_749.drop 16) [
  0xa5993e410000a599413d,
  0x0,
  0x0,
  0x9941,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_749_24 : Single.inspectRequests (items8_749.drop 24) [
  0x0] = true := by decide +kernel

theorem solved8_749 : Checked items8_749 :=
  Single.advanceRequests k8_749_0 (
  Single.advanceRequests k8_749_8 (
  Single.advanceRequests k8_749_16 (
  Single.advanceRequests k8_749_24 (
  Single.stop))))
end DFlat.Flat

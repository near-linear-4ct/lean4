import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_856 : Items := [
  ([5,7,8,8,6,7,8,7],[],[]),
  ([5,7,8,8,6,7,8,8],[],[]),
  ([5,7,8,8,6,8,5,8],[],[]),
  ([5,7,8,8,6,8,6,6],[],[]),
  ([5,7,8,8,6,8,6,7],[],[]),
  ([5,7,8,8,6,8,6,8],[],[]),
  ([5,7,8,8,6,8,7,6],[],[]),
  ([5,7,8,8,6,8,7,7],[],[]),
  ([5,7,8,8,6,8,7,8],[],[]),
  ([5,7,8,8,6,8,8,6],[],[]),
  ([5,7,8,8,6,8,8,7],[],[]),
  ([5,7,8,8,6,8,8,8],[],[]),
  ([5,7,8,8,7,5,8,6],[],[]),
  ([5,7,8,8,7,5,8,7],[],[]),
  ([5,7,8,8,7,5,8,8],[],[]),
  ([5,7,8,8,7,6,5,8],[],[]),
  ([5,7,8,8,7,6,6,6],unpack 28 5668344076591320128285400063851404746273676049325738013792231748535137937,[]),
  ([5,7,8,8,7,6,6,7],[],[]),
  ([5,7,8,8,7,6,6,8],[],[]),
  ([5,7,8,8,7,6,7,6],[],[]),
  ([5,7,8,8,7,6,7,7],[],[]),
  ([5,7,8,8,7,6,7,8],[],[]),
  ([5,7,8,8,7,6,8,6],[],[]),
  ([5,7,8,8,7,6,8,7],[],[])]

private theorem k8_856_0 : Single.inspectRequests (items8_856.drop 0) [
  0x0,
  0x0,
  0x0,
  0x5125,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_856_8 : Single.inspectRequests (items8_856.drop 8) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x5125,
  0x25,
  0x0,
  0x413d00005100000000813d513925] = true := by decide +kernel

private theorem k8_856_16 : Single.inspectRequests (items8_856.drop 16) [
  0x81393d000000a58d393d0000a9393d79350000000081393e00000081a699393d000000a58d393d00000000a6998d393e00a699a9393d7935410000000000a6993d393e4100003d0000003d00a78d00a6993d393e4179000000a58d393d0000a6993d0000a78d3e00a58da6993d39410000a9393d0000a6993d0000a78d3ea93d39417935000000a83d3935000000aa39413e0000003d00003daa39413e790000a8393d0000a6993daa39410000a8393d0000a6993daa39417935425125,
  0x2500002500000051257935,
  0x35,
  0x425125,
  0x350000008d5125,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem solved8_856 : Checked items8_856 :=
  Single.advanceRequests k8_856_0 (
  Single.advanceRequests k8_856_8 (
  Single.advanceRequests k8_856_16 (
  Single.stop)))
end DFlat.Flat

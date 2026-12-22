import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_280 : Items := [
  ([5,5,8,8,8,5,6,6],unpack 28 9836513571539007620610130510729011785179125120043175743497688711109364319,[]),
  ([5,5,8,8,8,5,6,7],unpack 19 4513810956376279212208994720230747989786235062879,[]),
  ([5,5,8,8,8,5,6,8],[],[]),
  ([5,5,8,8,8,5,7,6],unpack 7 5850582841641567,[]),
  ([5,5,8,8,8,5,7,7],unpack 16 31078397823038348199028666922889323301471,[]),
  ([5,5,8,8,8,5,7,8],[],[]),
  ([5,5,8,8,8,5,8,6],[],[]),
  ([5,5,8,8,8,5,8,7],[],[]),
  ([5,5,8,8,8,5,8,8],[],[]),
  ([5,5,8,8,8,6,5,6],unpack 14 50392914661464844876418212845144671,[]),
  ([5,5,8,8,8,6,5,7],unpack 16 14145841314097379098418502010072188668511,[]),
  ([5,5,8,8,8,6,5,8],unpack 3 84575,[]),
  ([5,5,8,8,8,6,6,6],unpack 18 3708247425507653574463859579756162412926028383,[]),
  ([5,5,8,8,8,6,6,7],unpack 12 489388364509210126193988291167,[]),
  ([5,5,8,8,8,6,6,8],[],[]),
  ([5,5,8,8,8,6,7,6],[],[]),
  ([5,5,8,8,8,6,7,7],[],[]),
  ([5,5,8,8,8,6,7,8],[],[]),
  ([5,5,8,8,8,6,8,6],[],[]),
  ([5,5,8,8,8,6,8,7],[],[]),
  ([5,5,8,8,8,6,8,8],[],[]),
  ([5,5,8,8,8,7,5,6],unpack 14 108805620546186178121207139031665247,[]),
  ([5,5,8,8,8,7,5,7],unpack 3 84575,[]),
  ([5,5,8,8,8,7,5,8],[],[]),
  ([5,5,8,8,8,7,6,6],unpack 7 11797435630307935,[]),
  ([5,5,8,8,8,7,6,7],[],[]),
  ([5,5,8,8,8,7,6,8],[],[]),
  ([5,5,8,8,8,7,7,6],[],[]),
  ([5,5,8,8,8,7,7,7],[],[]),
  ([5,5,8,8,8,7,7,8],[],[]),
  ([5,5,8,8,8,7,8,6],[],[])]

private theorem k8_280_0 : Single.inspectRequests (items8_280.drop 0) [
  0xab990000ab99aa8d3a25423ea93d00000000a899aa8d3a9a3ea93da525410000ad8ea93da78d3e00ac4200ad8ea93dac42a78d3e250000a626ad8ea93da78d3ea5254139,
  0xa84135a68d39000000a7358d3aa541000000a9429d35a68da5413925,
  0x0,
  0x993e8d91a639422500a52541,
  0x3da64126000000a739429d000000999d0000a8429d913da54125,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_280_8 : Single.inspectRequests (items8_280.drop 8) [
  0x0,
  0xa5254100a79900a93a00a93aa799422500a626a799a525413da839,
  0xa83d3aa5412500a741a63d00a942a63da5412539,
  0xa5413925,
  0xa78d3a3d000000a92542a88d3ea63d39000000a88d393e0000a78d3aa6393da52541,
  0xa63d8d390000a5413a000000a7423d9d00009da63d8da5413925,
  0x0,
  0x41] = true := by decide +kernel

private theorem k8_280_16 : Single.inspectRequests (items8_280.drop 16) [
  0x398d25,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa52541000000a699422500a525413d000000a6993d410000a7423da54125a88539,
  0x8525000000a541258539,
  0x25] = true := by decide +kernel

private theorem k8_280_24 : Single.inspectRequests (items8_280.drop 24) [
  0xa52541000000a525413e000000a525413e85390000a525410000a52541a685393d,
  0x3925,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem solved8_280 : Checked items8_280 :=
  Single.advanceRequests k8_280_0 (
  Single.advanceRequests k8_280_8 (
  Single.advanceRequests k8_280_16 (
  Single.advanceRequests k8_280_24 (
  Single.stop))))
end DFlat.Flat

import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_1043 : Items := [
  ([5,8,8,6,6,7,6,7],unpack 4 77401725,[]),
  ([5,8,8,6,6,7,6,8],[],[]),
  ([5,8,8,6,6,7,7,6],unpack 3 197285,[]),
  ([5,8,8,6,6,7,7,7],[],[]),
  ([5,8,8,6,6,7,7,8],[],[]),
  ([5,8,8,6,6,7,8,6],[],[]),
  ([5,8,8,6,6,7,8,7],[],[]),
  ([5,8,8,6,6,7,8,8],[],[]),
  ([5,8,8,6,6,8,6,6],unpack 16 32896286544622551895640416983290132759205,[]),
  ([5,8,8,6,6,8,6,7],[],[]),
  ([5,8,8,6,6,8,6,8],[],[]),
  ([5,8,8,6,6,8,7,6],[],[]),
  ([5,8,8,6,6,8,7,7],[],[]),
  ([5,8,8,6,6,8,7,8],[],[]),
  ([5,8,8,6,6,8,8,6],[],[]),
  ([5,8,8,6,6,8,8,7],[],[]),
  ([5,8,8,6,6,8,8,8],[],[]),
  ([5,8,8,6,7,6,6,6],unpack 57 39550271082768198614217718647066857263082058345010660791479837655618799029087100835271384126317577278837252005750477534407509737578405431271109533442695,[]),
  ([5,8,8,6,7,6,6,7],unpack 4 93140625,[]),
  ([5,8,8,6,7,6,6,8],[],[]),
  ([5,8,8,6,7,6,7,6],[],[]),
  ([5,8,8,6,7,6,7,7],[],[]),
  ([5,8,8,6,7,6,7,8],[],[]),
  ([5,8,8,6,7,6,8,6],[],[])]

private theorem k8_1043_0 : Single.inspectRequests (items8_1043.drop 0) [
  0xa535753132,
  0x0,
  0x813500007500003d0091000000913d81353100007500003d009100003d0099813500003d009900009975000000393d000000393d9100007600000076913da5998135314132,
  0x3d3531320081000000813539,
  0x0,
  0x8135,
  0x35,
  0x0] = true := by decide +kernel

private theorem k8_1043_8 : Single.inspectRequests (items8_1043.drop 8) [
  0xa88d259a3132a599413e00000000a642993132000000a79a3132a599413d,
  0x0,
  0x0,
  0x913d,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_1043_16 : Single.inspectRequests (items8_1043.drop 16) [
  0x0,
  0xaa99428d3e39000000a8998d3a0000ac998ea68d393d0000a7993e000000a9258d3aa7993d00000000b081259aa79900ae25af9aa7998d3e000000a581352500ab81ad258ea68da7993d3941,
  0xa53d8d39,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem solved8_1043 : Checked items8_1043 :=
  Single.advanceRequests k8_1043_0 (
  Single.advanceRequests k8_1043_8 (
  Single.advanceRequests k8_1043_16 (
  Single.stop)))
end DFlat.Flat

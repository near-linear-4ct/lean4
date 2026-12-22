import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_975 : Items := [
  ([5,8,6,8,6,7,7,6],[],[]),
  ([5,8,6,8,6,7,7,7],[],[]),
  ([5,8,6,8,6,7,7,8],[],[]),
  ([5,8,6,8,6,7,8,6],[],[]),
  ([5,8,6,8,6,7,8,7],[],[]),
  ([5,8,6,8,6,7,8,8],[],[]),
  ([5,8,6,8,6,8,6,6],[],[]),
  ([5,8,6,8,6,8,6,7],[],[]),
  ([5,8,6,8,6,8,6,8],[],[]),
  ([5,8,6,8,6,8,7,6],[],[]),
  ([5,8,6,8,6,8,7,7],[],[]),
  ([5,8,6,8,6,8,7,8],[],[]),
  ([5,8,6,8,6,8,8,6],[],[]),
  ([5,8,6,8,6,8,8,7],[],[]),
  ([5,8,6,8,6,8,8,8],[],[]),
  ([5,8,6,8,7,5,8,7],[],[]),
  ([5,8,6,8,7,5,8,8],[],[]),
  ([5,8,6,8,7,6,6,6],unpack 23 239552475267197146402043134660467685571673159949123557602961,[]),
  ([5,8,6,8,7,6,6,7],[],[]),
  ([5,8,6,8,7,6,6,8],[],[]),
  ([5,8,6,8,7,6,7,6],[],[]),
  ([5,8,6,8,7,6,7,7],[],[]),
  ([5,8,6,8,7,6,7,8],[],[]),
  ([5,8,6,8,7,6,8,6],[],[]),
  ([5,8,6,8,7,6,8,7],[],[])]

private theorem k8_975_0 : Single.inspectRequests (items8_975.drop 0) [
  0x350000358141,
  0x39,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_975_8 : Single.inspectRequests (items8_975.drop 8) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_975_16 : Single.inspectRequests (items8_975.drop 16) [
  0x0,
  0x3d00003d00a69900a6993d39413e00000000a58d393d0000a6993d00a699000081a6993d39413e79000000a58d393d0000a6993d000000a89aa6998d3e0000a7258ea58da6993d39410000000000828d3e3900a9393d0000a6993e00000000828d3aa6993d0000a6990000a89a82a6998d3ea93d39417935,
  0x7935,
  0x0,
  0x35,
  0x35,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_975_24 : Single.inspectRequests (items8_975.drop 24) [
  0x0] = true := by decide +kernel

theorem solved8_975 : Checked items8_975 :=
  Single.advanceRequests k8_975_0 (
  Single.advanceRequests k8_975_8 (
  Single.advanceRequests k8_975_16 (
  Single.advanceRequests k8_975_24 (
  Single.stop))))
end DFlat.Flat

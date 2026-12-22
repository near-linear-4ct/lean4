import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_252 : Items := [
  ([5,5,8,6,8,7,5,8],[],[]),
  ([5,5,8,6,8,7,6,6],unpack 26 35311557611782744018001167759653599969915286620317816429269078854239,[]),
  ([5,5,8,6,8,7,6,7],unpack 3 84575,[]),
  ([5,5,8,6,8,7,6,8],[],[]),
  ([5,5,8,6,8,7,7,6],unpack 3 84575,[]),
  ([5,5,8,6,8,7,7,7],[],[]),
  ([5,5,8,6,8,7,7,8],[],[]),
  ([5,5,8,6,8,7,8,6],[],[]),
  ([5,5,8,6,8,7,8,7],[],[]),
  ([5,5,8,6,8,7,8,8],[],[]),
  ([5,5,8,6,8,8,5,6],unpack 16 32779790126792443346904142078077028092511,[]),
  ([5,5,8,6,8,8,5,7],unpack 3 84575,[]),
  ([5,5,8,6,8,8,5,8],[],[]),
  ([5,5,8,6,8,8,6,6],unpack 6 26479144553055,[]),
  ([5,5,8,6,8,8,6,7],[],[]),
  ([5,5,8,6,8,8,6,8],[],[]),
  ([5,5,8,6,8,8,7,6],unpack 3 84575,[]),
  ([5,5,8,6,8,8,7,7],[],[]),
  ([5,5,8,6,8,8,7,8],[],[]),
  ([5,5,8,6,8,8,8,6],[],[]),
  ([5,5,8,6,8,8,8,7],[],[]),
  ([5,5,8,6,8,8,8,8],[],[]),
  ([5,5,8,7,5,5,8,7],unpack 37 26401984143589935011733146476349152726952103231063077089078277857409796344300606267697751843228255,[]),
  ([5,5,8,7,5,5,8,8],unpack 12 168662078045122406697333246559,[])]

private theorem k8_252_0 : Single.inspectRequests (items8_252.drop 0) [
  0x39000000853925,
  0x8d42250000008d3ea5254100000000a99942250000a7999aa525413e00000000aa25428e000000a7998e9aa525413e853900000000854225008d000085008da52541000000a899422500a626a799a52541ab85393d,
  0x390000850000a541853925,
  0x0,
  0xa52541,
  0x41003d25,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_252_8 : Single.inspectRequests (items8_252.drop 8) [
  0x0,
  0x0,
  0xa8993d0000a726a8993d41000000a9993e4200a629a8993da54125,
  0xa54125,
  0x0,
  0xa525413e0000a699a525413d,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_252_16 : Single.inspectRequests (items8_252.drop 16) [
  0xa52541,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x6d00009d00000000a839429d326d3500006d00000000a629326d429d00a6290000a629a839429d0000a839a629320000a8394200a629ad42329d6d352500aaa73536000000ac6d429daaa73536253100a9a52526000000ab9d326da9a52526350000a7353600a525a9a52536263141,
  0x6d250000a62925000000a541a62932256d3500a8a7353631] = true := by decide +kernel

theorem solved8_252 : Checked items8_252 :=
  Single.advanceRequests k8_252_0 (
  Single.advanceRequests k8_252_8 (
  Single.advanceRequests k8_252_16 (
  Single.stop)))
end DFlat.Flat

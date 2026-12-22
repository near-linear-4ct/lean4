import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items7_324 : Items := [
  ([6,8,8,8,7,7,7],[],[]),
  ([6,8,8,8,7,7,8],[],[]),
  ([6,8,8,8,7,8,7],[],[]),
  ([6,8,8,8,7,8,8],[],[]),
  ([6,8,8,8,8,7,7],[],[]),
  ([6,8,8,8,8,7,8],[],[]),
  ([6,8,8,8,8,8,7],[],[]),
  ([6,8,8,8,8,8,8],[],[]),
  ([7,7,7,7,7,7,7],[],[]),
  ([7,7,7,7,7,7,8],[],[]),
  ([7,7,7,7,7,8,8],[],[]),
  ([7,7,7,7,8,7,8],[],[]),
  ([7,7,7,7,8,8,8],[],[]),
  ([7,7,7,8,7,7,8],[],[]),
  ([7,7,7,8,7,8,8],[],[]),
  ([7,7,7,8,8,7,8],[],[]),
  ([7,7,7,8,8,8,8],[],[]),
  ([7,7,8,7,7,8,8],[],[]),
  ([7,7,8,7,8,7,8],[],[]),
  ([7,7,8,7,8,8,8],[],[]),
  ([7,7,8,8,7,8,8],[],[]),
  ([7,7,8,8,8,7,8],[],[]),
  ([7,7,8,8,8,8,8],[],[]),
  ([7,8,7,8,7,8,8],[],[]),
  ([7,8,7,8,8,8,8],[],[]),
  ([7,8,8,7,8,8,8],[],[]),
  ([7,8,8,8,8,8,8],[],[]),
  ([8,8,8,8,8,8,8],[],[])]

private theorem k7_324_0 : Single.inspectRequests (items7_324.drop 0) [
  0x35,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k7_324_8 : Single.inspectRequests (items7_324.drop 8) [
  0x4900006d650000490065000055003500003565857d0000890000002d656d00007d0000656d00007d0000218900007100216d495541,
  0x6100006155,
  0x55,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k7_324_16 : Single.inspectRequests (items7_324.drop 16) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k7_324_24 : Single.inspectRequests (items7_324.drop 24) [
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem solved7_324 : Checked items7_324 :=
  Single.advanceRequests k7_324_0 (
  Single.advanceRequests k7_324_8 (
  Single.advanceRequests k7_324_16 (
  Single.advanceRequests k7_324_24 (
  Single.stop))))
end DFlat.Flat

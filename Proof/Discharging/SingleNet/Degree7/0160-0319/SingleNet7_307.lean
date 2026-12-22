import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items7_307 : Items := [
  ([6,7,8,6,7,8,7],unpack 9 3188123099483613216341,[]),
  ([6,7,8,6,7,8,8],[],[]),
  ([6,7,8,6,8,6,8],[],[]),
  ([6,7,8,6,8,7,7],[],[]),
  ([6,7,8,6,8,7,8],[],[]),
  ([6,7,8,6,8,8,7],[],[]),
  ([6,7,8,6,8,8,8],[],[]),
  ([6,7,8,7,6,8,7],unpack 9 3188123099483613216341,[]),
  ([6,7,8,7,6,8,8],[],[]),
  ([6,7,8,7,7,6,8],[],[]),
  ([6,7,8,7,7,7,7],[],[]),
  ([6,7,8,7,7,7,8],[],[]),
  ([6,7,8,7,7,8,7],[],[]),
  ([6,7,8,7,7,8,8],[],[]),
  ([6,7,8,7,8,6,8],[],[]),
  ([6,7,8,7,8,7,7],[],[]),
  ([6,7,8,7,8,7,8],[],[]),
  ([6,7,8,7,8,8,7],[],[]),
  ([6,7,8,7,8,8,8],[],[]),
  ([6,7,8,8,6,8,7],[],[]),
  ([6,7,8,8,6,8,8],[],[]),
  ([6,7,8,8,7,6,8],[],[]),
  ([6,7,8,8,7,7,7],[],[]),
  ([6,7,8,8,7,7,8],[],[]),
  ([6,7,8,8,7,8,7],[],[]),
  ([6,7,8,8,7,8,8],[],[]),
  ([6,7,8,8,8,6,8],[],[]),
  ([6,7,8,8,8,7,7],[],[]),
  ([6,7,8,8,8,7,8],[],[]),
  ([6,7,8,8,8,8,7],[],[]),
  ([6,7,8,8,8,8,8],[],[]),
  ([6,8,6,8,6,8,7],[],[]),
  ([6,8,6,8,6,8,8],[],[]),
  ([6,8,6,8,7,7,7],[],[]),
  ([6,8,6,8,7,7,8],[],[]),
  ([6,8,6,8,7,8,7],[],[]),
  ([6,8,6,8,7,8,8],[],[]),
  ([6,8,6,8,8,7,7],[],[]),
  ([6,8,6,8,8,7,8],[],[])]

private theorem k7_307_0 : Single.inspectRequests (items7_307.drop 0) [
  0x4900000049893900000089390000490000004989396d2d0000006d2d00002d0000006d2d893900006d000000896d2d0000006d2d00006d0000000000a586354e250085004d003e6d2d89394921,
  0x2d0000002d4921,
  0x21,
  0x49000000894921,
  0x0,
  0x39000000394921,
  0x0,
  0x490000004989390000008939000049000000498939652d000000652d00002d000000652d893900006500000089652d000000652d0000650000000000a586354e250085004d003e652d89394921] = true := by decide +kernel

private theorem k7_307_8 : Single.inspectRequests (items7_307.drop 8) [
  0x2d0000002d4921,
  0x49000000714921,
  0x710000007149210000004921350000004921000049000000714921398900008900000089492131,
  0x21,
  0x21,
  0x0,
  0x0,
  0x21] = true := by decide +kernel

private theorem k7_307_16 : Single.inspectRequests (items7_307.drop 16) [
  0x0,
  0x21,
  0x0,
  0x39000000394921,
  0x0,
  0x31000000314921,
  0x210089000000893935,
  0x0] = true := by decide +kernel

private theorem k7_307_24 : Single.inspectRequests (items7_307.drop 24) [
  0x21,
  0x0,
  0x0,
  0x21,
  0x0,
  0x21,
  0x0,
  0x39] = true := by decide +kernel

private theorem k7_307_32 : Single.inspectRequests (items7_307.drop 32) [
  0x0,
  0x890035,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem solved7_307 : Checked items7_307 :=
  Single.advanceRequests k7_307_0 (
  Single.advanceRequests k7_307_8 (
  Single.advanceRequests k7_307_16 (
  Single.advanceRequests k7_307_24 (
  Single.advanceRequests k7_307_32 (
  Single.stop)))))
end DFlat.Flat

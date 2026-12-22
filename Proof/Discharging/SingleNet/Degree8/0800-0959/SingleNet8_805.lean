import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_805 : Items := [
  ([5,7,7,8,7,5,7,8],[],[]),
  ([5,7,7,8,7,5,8,6],[],[]),
  ([5,7,7,8,7,5,8,7],[],[]),
  ([5,7,7,8,7,5,8,8],[],[]),
  ([5,7,7,8,7,6,5,8],unpack 3 166545,[]),
  ([5,7,7,8,7,6,6,6],unpack 60 4191690601213931972526136988832755428684663098592451785981652351469193221053193689323015027622284268914052752738457816139577583491885208764155632154888935645831,[]),
  ([5,7,7,8,7,6,6,7],unpack 8 6400575012949271175,[]),
  ([5,7,7,8,7,6,6,8],[],[]),
  ([5,7,7,8,7,6,7,6],unpack 3 197285,[]),
  ([5,7,7,8,7,6,7,7],[],[]),
  ([5,7,7,8,7,6,7,8],[],[]),
  ([5,7,7,8,7,6,8,6],[],[]),
  ([5,7,7,8,7,6,8,7],[],[]),
  ([5,7,7,8,7,6,8,8],[],[]),
  ([5,7,7,8,7,7,5,8],[],[]),
  ([5,7,7,8,7,7,6,6],unpack 3 197285,[]),
  ([5,7,7,8,7,7,6,7],[],[]),
  ([5,7,7,8,7,7,6,8],[],[]),
  ([5,7,7,8,7,7,7,6],[],[]),
  ([5,7,7,8,7,7,7,7],[],[]),
  ([5,7,7,8,7,7,7,8],[],[]),
  ([5,7,7,8,7,7,8,6],[],[]),
  ([5,7,7,8,7,7,8,7],[],[]),
  ([5,7,7,8,7,7,8,8],[],[]),
  ([5,7,7,8,7,8,5,8],[],[]),
  ([5,7,7,8,7,8,6,6],[],[]),
  ([5,7,7,8,7,8,6,7],[],[]),
  ([5,7,7,8,7,8,6,8],[],[]),
  ([5,7,7,8,7,8,7,6],[],[]),
  ([5,7,7,8,7,8,7,7],[],[]),
  ([5,7,7,8,7,8,7,8],[],[]),
  ([5,7,7,8,7,8,8,6],[],[]),
  ([5,7,7,8,7,8,8,7],[],[]),
  ([5,7,7,8,7,8,8,8],[],[])]

private theorem k8_805_0 : Single.inspectRequests (items8_805.drop 0) [
  0x35,
  0x7935,
  0x41,
  0x0,
  0x353d41000000007935a5813d39,
  0xa68d393d000000a7993d0000b09a8da79900a68d00a68d81a7993d393e410000000000818d3e3900000081a68d393d0000a79900000000818d3aa7993d0000b09aa8818da7990000ae258ea68d00ac8ea68d81a7993d393e41790000000000ab99428d3e39000000a9998d3a0000ad998ea68d393d0000a7993e0000000029aa258d3aa7993d00000000a581259aa79900af25b09aa7998d3e0000a581250000005d29ae258ea68da7993d394100000000820000ab99420000ab9942828d3e3900000000a999828d3ab1393d00000000b08d3a9aa7993e0000008200aa25000029aa25828d3aa7993d00008200000000a58125829aa79900b09a00af25b09a82a7998d3eb13d39417935,
  0x813900000000a63d8d393a0000000000a5818d82393a7935,
  0x35] = true := by decide +kernel

private theorem k8_805_8 : Single.inspectRequests (items8_805.drop 8) [
  0x35000079000000a59925793541,
  0x39000000397935,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x85399aa5993e410000008539000085a599413d] = true := by decide +kernel

private theorem k8_805_16 : Single.inspectRequests (items8_805.drop 16) [
  0x0,
  0x0,
  0x39,
  0x39,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_805_24 : Single.inspectRequests (items8_805.drop 24) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

private theorem k8_805_32 : Single.inspectRequests (items8_805.drop 32) [
  0x0,
  0x0] = true := by decide +kernel

theorem solved8_805 : Checked items8_805 :=
  Single.advanceRequests k8_805_0 (
  Single.advanceRequests k8_805_8 (
  Single.advanceRequests k8_805_16 (
  Single.advanceRequests k8_805_24 (
  Single.advanceRequests k8_805_32 (
  Single.stop)))))
end DFlat.Flat

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_9

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_296_0 : manyTenRequests ledger ((pack7_296.zip asks7_296).drop 0) [
  0x0,
  0xa8493d3e393271000000353d0000a9493ea53d390000a53d390000000035898500000085353d0000a625490000ac8536ab35a9493ea53d39327121000000a849393d0000000035898500000085353d0000a625490000ac8536ab35a9493ea53d3921000000353d0000aa493eb33d3900000000ad363aae35898500a74900af3ab185353d0000ac8536b235a53db0493921713122,
  0x712100000000a53d4921713122,
  0x3122,
  0x7d3921220089000000893935,
  0x0,
  0x0,
  0x39,
  0x0,
  0x0,
  0x39,
  0x0,
  0x0,
  0x353d0000a6493ea53d392122,
  0x0,
  0x0,
  0x89392122,
  0x0,
  0x0,
  0x39,
  0x0,
  0x0,
  0x39,
  0x0,
  0x0,
  0xa53d392122,
  0x0,
  0x0,
  0x89392122,
  0x0,
  0x0,
  0x39] = true := by decide +kernel

theorem verified7_296 : Complete ledger (pack7_296.zip asks7_296) :=
    (severalTenRequests k7_296_0
    (endOf ledger))
end DFlat.Cartwheel

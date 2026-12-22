import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_24

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_799_0 : manyTenRequests ledger ((pack8_799.zip asks8_799).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x8539,
  0x0,
  0x293e8539000029000025002900a5998d000000512500290000250029a59985393e4100008d000029008da59941000029000029a5994100005100290000510029a5994185393d,
  0x39,
  0x0,
  0x0,
  0x2941,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x2500293e410000a599413d,
  0x0] = true := by decide +kernel

theorem verified8_799 : Complete ledger (pack8_799.zip asks8_799) :=
    (severalTenRequests k8_799_0
    (endOf ledger))
end DFlat.Cartwheel

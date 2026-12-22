import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_20

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_657_0 : manyTenRequests ledger ((pack8_657.zip asks8_657).drop 0) [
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
  0x0,
  0x79254100000000003a41257935,
  0x913d364179250000000000913d41250000003d00003a00a5913d41257935,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_657 : Complete ledger (pack8_657.zip asks8_657) :=
    (severalTenRequests k8_657_0
    (endOf ledger))
end DFlat.Cartwheel

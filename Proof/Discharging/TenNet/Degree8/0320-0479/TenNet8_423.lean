import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_13

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_423_0 : manyTenRequests ledger ((pack8_423.zip asks8_423).drop 0) [
  0xa551250000a6512900a55125850000a6512900a551250000a65129000041003ea551258539,
  0x413d0000250000003d4100a551258539,
  0x0,
  0x8539000000a89942008d250000a799290000a799aba799859a2500a799aa258d410000850000a89942ad8525000000a6519a29a79900a551aba7999a2500000000a6518e9a29a799ad258541393e00a92500ac29a799a92500a799a9258d4100a92500ac29a925a799410000008e29a92500008eac29a799a9254185393d,
  0x85000000a551258539,
  0x0,
  0x0,
  0xa55129250000a6512900003d00003d912541,
  0x9d003d,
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
  0xa55125,
  0x41,
  0x0,
  0xa699422500a59900a8a5999a25413e00a72500a929a725a599413d,
  0x0,
  0x0,
  0x0,
  0x913d,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_423 : Complete ledger (pack8_423.zip asks8_423) :=
    (severalTenRequests k8_423_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_29

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_950_0 : manyTenRequests ledger ((pack8_950.zip asks8_950).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xad99428d3e39000000af998ea68d393d0000a7993e000000ac258d3aa7993d0000a79900b29aa7998d3e0000b0258ea68da7993d39410000000000aa2599420000b425ad99428d3e39000000a8998d3a0000a9429900a55daf998ea68d393d000000b28d9aa7993e000000a55d2500ab9aac258d3aa7993d0000a55d25000000a55db38e259aa79900b125b29aa7998d3e0000ab9aa55d2500a55dae81b0258ea68da7993d39412d,
  0xa55d00a55da63d8d2d39,
  0x0,
  0x0,
  0xa599252d41,
  0x39,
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
  0x392d0000a69900a6998d41000000008e2d8500000000a98d259a2da6990000000000a98d252d8e9aa6998541393e00008d000000852d008da69941000000a742992d0000a55d2da6994100000000a742998e2d0000a55da89a2da6994185393d,
  0x39,
  0x0,
  0x0,
  0x912d41,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_950 : Complete ledger (pack8_950.zip asks8_950) :=
    (severalTenRequests k8_950_0
    (endOf ledger))
end DFlat.Cartwheel

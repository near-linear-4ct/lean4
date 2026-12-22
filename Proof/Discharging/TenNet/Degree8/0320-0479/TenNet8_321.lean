import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_10

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_321_0 : manyTenRequests ledger ((pack8_321.zip asks8_321).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa54125000000a8993d410000a8993da5412575000000a8993d410000a8993da541250000a8993d0000a726a8993d41000000a9993e420000a62942a8993da541257531,
  0x310000750000a541753125,
  0x25,
  0x0,
  0x75310000007531a525413e0000007531000075a52500a52500a699a5257531413d,
  0x3125,
  0x0,
  0x0,
  0x913d00003da52541,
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
  0xa54125750000a54125000000a6993d410000a6993da541257531,
  0x753125,
  0x0] = true := by decide +kernel

theorem verified8_321 : Complete ledger (pack8_321.zip asks8_321) :=
    (severalTenRequests k8_321_0
    (endOf ledger))
end DFlat.Cartwheel

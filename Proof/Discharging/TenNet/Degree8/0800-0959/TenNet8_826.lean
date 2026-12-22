import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_25

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_826_0 : manyTenRequests ledger ((pack8_826.zip asks8_826).drop 0) [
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
  0x3925,
  0x0,
  0x393d0000000085393e0000a599393d410000000000a5998541393e0000008d41000000a5994185393d000000000000a5998541393e0000008d41000000a5994185393d425125,
  0x25,
  0x0,
  0x0,
  0x25,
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
  0x41000000425125,
  0x0] = true := by decide +kernel

theorem verified8_826 : Complete ledger (pack8_826.zip asks8_826) :=
    (severalTenRequests k8_826_0
    (endOf ledger))
end DFlat.Cartwheel

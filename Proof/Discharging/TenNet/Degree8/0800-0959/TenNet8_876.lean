import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_27

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_876_0 : manyTenRequests ledger ((pack8_876.zip asks8_876).drop 0) [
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
  0x25,
  0x0,
  0xa5993d410000000031413e0000a599413d000000000031413e0000a599413d425125,
  0x0,
  0x0,
  0x0,
  0x4100003100000031425125,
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
  0x425125,
  0x3531,
  0x0] = true := by decide +kernel

theorem verified8_876 : Complete ledger (pack8_876.zip asks8_876) :=
    (severalTenRequests k8_876_0
    (endOf ledger))
end DFlat.Cartwheel

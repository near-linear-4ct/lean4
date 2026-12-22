import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_26

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_842_0 : manyTenRequests ledger ((pack8_842.zip asks8_842).drop 0) [
  0x0,
  0x41000000425125,
  0x0,
  0x0,
  0x4100003100000031425125,
  0x41000000425125,
  0x0,
  0x0,
  0x3100003d0000352539,
  0x31,
  0x313d000000006d313e000031a5993d41000000a5990000a5996d31413e000031000031a599413d00000000a5990000a5996d31413e00a699000031a599413d425125,
  0x25,
  0x0,
  0x0,
  0x31410000006d31000000006d31425125,
  0x0,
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
  0x25,
  0x0,
  0xa5993d410000000031413e0000a599413d000000000031413e0000a599413d425125,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_842 : Complete ledger (pack8_842.zip asks8_842) :=
    (severalTenRequests k8_842_0
    (endOf ledger))
end DFlat.Cartwheel

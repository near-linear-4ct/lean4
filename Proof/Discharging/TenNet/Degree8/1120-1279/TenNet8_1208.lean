import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_37

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1208_0 : manyTenRequests ledger ((pack8_1208.zip asks8_1208).drop 0) [
  0x0,
  0x0,
  0x0,
  0x85399aa599413e0000008539000075a599413d,
  0x0,
  0x0,
  0x0,
  0x35,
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
  0x0] = true := by decide +kernel

theorem verified8_1208 : Complete ledger (pack8_1208.zip asks8_1208) :=
    (severalTenRequests k8_1208_0
    (endOf ledger))
end DFlat.Cartwheel

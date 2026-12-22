import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_33

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_1085_0 : manyTenRequests ledger ((pack8_1085.zip asks8_1085).drop 0) [
  0x0,
  0xa8259942313200000000000000ab8e3539aa8d259a3132a699413e00000000a74299313200000000a99a35000039a535753132a699413d,
  0x0,
  0x0,
  0x0,
  0x813531000000813500007500003d009100003d00998135314132,
  0x810039,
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
  0xa599413e0000a599413d,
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

theorem verified8_1085 : Complete ledger (pack8_1085.zip asks8_1085) :=
    (severalTenRequests k8_1085_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_19

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_633_0 : manyTenRequests ledger ((pack8_633.zip asks8_633).drop 0) [
  0x0,
  0x0,
  0x0,
  0x753100000000a5514132750000a5514100a551000079a639a55141753125,
  0x3d0000000075314125,
  0x0,
  0x85412500000000008539a69942250000000085399aa59900000075a8853900000075310000318d00000035310000a5993175a885399a25413e000000853900008d00003100750000007531853925000000750000318539a59900003100000035310000317539000031a78da83985a59925413d,
  0x310000317525,
  0x0,
  0x0,
  0x910075000000753135,
  0x3500750039,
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
  0x753125413e000000007531413d,
  0x0,
  0x0,
  0x0,
  0x3d,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_633 : Complete ledger (pack8_633.zip asks8_633) :=
    (severalTenRequests k8_633_0
    (endOf ledger))
end DFlat.Cartwheel

import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_11

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_364_0 : manyTenRequests ledger ((pack8_364.zip asks8_364).drop 0) [
  0x3900000039793500003da541000000793500a5410000a5417935398d25,
  0x0,
  0x0,
  0x41,
  0x41,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa8993d00a72600a726a8993d41000000a999ab393e42000000793500a629aa4239a8993da54125,
  0xa629a54125,
  0x0,
  0x0,
  0x853942250000000085399aa525413e00000085250000008539a525413d,
  0x0,
  0x0,
  0x0,
  0x3900003941,
  0x8d0039,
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

theorem verified8_364 : Complete ledger (pack8_364.zip asks8_364) :=
    (severalTenRequests k8_364_0
    (endOf ledger))
end DFlat.Cartwheel

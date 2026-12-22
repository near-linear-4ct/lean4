import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_18

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_592_0 : manyTenRequests ledger ((pack8_592.zip asks8_592).drop 0) [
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
  0x41,
  0x0,
  0x0,
  0xa65141260000000000999d423e000000399900b03aad39aa35423da55100000000003136a935819d00a79d990000ae3aa9359da8993d00ac9daf3eab3d39a5514125,
  0xa5513d4125,
  0x0,
  0xaa994225000000ae8d269aa79900b03900a551b0398d0000af3581a551b039ae8da7999a25413e000000a6398d00a88da94299250000ab5100ac9aa6398d26a7990000af3581ad8db039ac9aa551a79925413d,
  0xa5514125,
  0x0,
  0x0,
  0x994100009100a5510099000000008135000039aa35a551a6998d3e914125000000008100a8813500008139254100000000994225000000992600000000313681a935a78d2541913d,
  0x350081003900009d00000000393e91009d41000000910000919d413d25,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_592 : Complete ledger (pack8_592.zip asks8_592) :=
    (severalTenRequests k8_592_0
    (endOf ledger))
end DFlat.Cartwheel

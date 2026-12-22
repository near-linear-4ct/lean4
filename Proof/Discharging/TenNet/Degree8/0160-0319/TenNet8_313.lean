import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_9

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_313_0 : manyTenRequests ledger ((pack8_313.zip asks8_313).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa54125,
  0x0,
  0x0,
  0x0,
  0x3d,
  0x0,
  0x0,
  0x0,
  0x41,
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
  0xae26423235000000a839ab69a62932350000af363200a629ac99a839ad3235422500aa3600aa36b14225a7353100a92600a926b23235a525b03141,
  0xb099429d323500009da73531000000a839ab69a629323500000000ac693236420000a6294200a629ae4232359d00aa3600af429da7353125000000ad9d3235a9a5252600a735a9a525a735263141,
  0xa541a6293235250000a83625a73531] = true := by decide +kernel

theorem verified8_313 : Complete ledger (pack8_313.zip asks8_313) :=
    (severalTenRequests k8_313_0
    (endOf ledger))
end DFlat.Cartwheel

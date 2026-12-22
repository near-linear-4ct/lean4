import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_27

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_887_0 : manyTenRequests ledger ((pack8_887.zip asks8_887).drop 0) [
  0x0,
  0x0,
  0x0,
  0x3d4100003d0000003d425125,
  0x0,
  0x0,
  0x0,
  0x5125,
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
  0x0,
  0x0,
  0x0,
  0x5125,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified8_887 : Complete ledger (pack8_887.zip asks8_887) :=
    (severalTenRequests k8_887_0
    (endOf ledger))
end DFlat.Cartwheel

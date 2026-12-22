import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_9

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_301_0 : manyTenRequests ledger ((pack7_301.zip asks7_301).drop 0) [
  0x39,
  0x0,
  0x0,
  0x39,
  0x0,
  0x0,
  0x39000000353900003989310000008939000089000000a57e007d00853589393179,
  0x31,
  0x0,
  0x39,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x7131,
  0x0,
  0x8900003935,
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

theorem verified7_301 : Complete ledger (pack7_301.zip asks7_301) :=
    (severalTenRequests k7_301_0
    (endOf ledger))
end DFlat.Cartwheel

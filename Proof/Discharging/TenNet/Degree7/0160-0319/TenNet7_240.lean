import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords7
import NineAsksPack7_7

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k7_240_0 : manyTenRequests ledger ((pack7_240.zip asks7_240).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x710079000000a73a857100a685793500000000a821aa79853a36000000ae853a0000ae853a7a36710000a73a850000a73a852e0000a73a852dad713531000000007186a58500a5857936000000af6d327100a98679a585350000710000ac7aab7986a58500007ab086a585713600a98600a9862e00a9862da585ad71353139,
  0xa9853a890000a83585a689396d007932710000000000007936a7353a890000aa3585a589397131,
  0x31,
  0x0,
  0x350000357d000000313500000079357d39,
  0x890035,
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
  0xa879853a360000a63a8535000000a97986a5853600a786a5853539,
  0x0,
  0x0,
  0x0,
  0x357d00003500000079357d39,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0] = true := by decide +kernel

theorem verified7_240 : Complete ledger (pack7_240.zip asks7_240) :=
    (severalTenRequests k7_240_0
    (endOf ledger))
end DFlat.Cartwheel

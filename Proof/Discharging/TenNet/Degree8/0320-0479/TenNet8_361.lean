import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_11

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_361_0 : manyTenRequests ledger ((pack8_361.zip asks8_361).drop 0) [
  0x813500008d0000a5418d00a5418135250000000000412635360000009d003d36a541250000000000a64126823536000000a54182000091a54100a891a781a541823536258d39,
  0x39,
  0x39,
  0xa52541,
  0x41,
  0x0,
  0x0,
  0x0,
  0x41,
  0x0,
  0x0,
  0xa8993d00a72600a72600a72639a8993d41000000a999ab393e4200000000000035853681a6294200a629aa4239a8993da54125,
  0xa629a54125,
  0x0,
  0x0,
  0xa99942250000a7999aa525413e000000a899422500a626a799a525413d,
  0x0,
  0x0,
  0x0,
  0x3d00003d914225000081a52541,
  0x81000000352539,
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
  0xa54125] = true := by decide +kernel

theorem verified8_361 : Complete ledger (pack8_361.zip asks8_361) :=
    (severalTenRequests k8_361_0
    (endOf ledger))
end DFlat.Cartwheel

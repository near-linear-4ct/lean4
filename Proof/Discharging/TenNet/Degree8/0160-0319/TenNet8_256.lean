import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_8

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_256_0 : manyTenRequests ledger ((pack8_256.zip asks8_256).drop 0) [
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
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x9d326d35000000006d429d000000a839429d0000a629320000ab42329d6d35250000a7353600009daaa7353625310000a5252600006da9a52526350000a7353600a525a9a52536263141,
  0xa52932256d350000a6353631,
  0xa52932256d350000a6353631,
  0xb069326d422500006da52541000000a629ab99a839422500000000ac994226320000a6293200a839ae3242256d00a92600af326da5254135000000ad6d4225aaa7353600a525aaa735a525364131,
  0x9d326d35000000006d429d000000a629429d0000a629320000aa42329d6d35250000a7353600009da9a7353625310000a5252600006da8a52526350000a7353600a525a8a52536263141] = true := by decide +kernel

theorem verified8_256 : Complete ledger (pack8_256.zip asks8_256) :=
    (severalTenRequests k8_256_0
    (endOf ledger))
end DFlat.Cartwheel

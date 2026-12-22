import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_6

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_210_0 : manyTenRequests ledger ((pack8_210.zip asks8_210).drop 0) [
  0x3d4100a54125000000003d412629,
  0x0,
  0x0,
  0x0,
  0x250029000029a52541,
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
  0xa5412a395d250000a6252629,
  0x5d250000a5252629,
  0x3d0000003da98d3e3900003d0000b08eab3da98d3e395d0000005d3900aa99ab3d00b08eab3da98d3900af9aaa99ab3d00aa99b08eab3da98d395d3e41000000ad993e42ab3d0000a98d3eab3dae4239000000ad993e42ab3d00ab3dae423900000000ac8d3aad993e42ab3d00ae4200a98dae423eab3d392a5da54125000000a98d39ab3d00aa99ab3d00b08eab3da98d39413eb15da8a625a7a525412629,
  0xa88d2a5d39000000a5412a5d00a88da54100a5410000a9429da88da5412a5d3925000000a88d5d39a7a6252629,
  0x2500002629,
  0x29,
  0xa7992a5d422500a6252900005d00002629a52541,
  0xa726412a5d000000913da54100a54100009d00009d00009d913da5412a5d250000004100000091413d5da8a6252629,
  0x29,
  0x29,
  0x2900a52541,
  0x2500004129,
  0x0,
  0x0,
  0x41,
  0x29] = true := by decide +kernel

theorem verified8_210 : Complete ledger (pack8_210.zip asks8_210) :=
    (severalTenRequests k8_210_0
    (endOf ledger))
end DFlat.Cartwheel

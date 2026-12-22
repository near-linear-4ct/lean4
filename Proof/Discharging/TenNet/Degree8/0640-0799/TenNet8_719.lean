import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_22

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_719_0 : manyTenRequests ledger ((pack8_719.zip asks8_719).drop 0) [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xa55d2d3d41,
  0x0,
  0xaa2599423e00000000a55d2500000000002a515531a55daa2599423e2d000000a55d252d00000000a9315d2e000000a9315d2eac8d259a00a55d00ad31a55d25000000af295131a55d00ac8dad31a55d259a2da6993e410000a8429900ae25a55d0000a78d31a55da842992d0000000000515500ab9a253100a9315d2e0000002955ae2500af290000b02a51af2955ae2531a55d2da699413d,
  0xa55d2d,
  0x0,
  0x0,
  0x3d0000990000a55d913d2d00000000a55d25912d000000a55d252d0000a55d00a731a55d252d913da69941,
  0x0,
  0x0,
  0x0,
  0xa55d252d41,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x3d41,
  0x0,
  0xa55da92599423e2d00000000aa8d259a0000a55d2500000000295131a55d00ab31a55d259a2da6993e410000a7429900a55d00a55da742992d000000a8315d2e0000000051ad2955ac2531a55d2da699413d,
  0x0,
  0x0,
  0x0,
  0x3d0000990000a55d913d2d00000000a55d25912d000000a55d252d0000a55d00a731a55d252d913da69941,
  0x0] = true := by decide +kernel

theorem verified8_719 : Complete ledger (pack8_719.zip asks8_719) :=
    (severalTenRequests k8_719_0
    (endOf ledger))
end DFlat.Cartwheel

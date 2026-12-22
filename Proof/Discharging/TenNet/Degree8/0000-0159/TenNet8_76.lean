import TenRequests
import DFlat.Cartwheel.TenLedger
import DFlat.Cartwheel.AllWords8
import NineAsksPack8_2

namespace DFlat.Cartwheel
open Tree Tree.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem k8_76_0 : manyTenRequests ledger ((pack8_76.zip asks8_76).drop 0) [
  0x0,
  0x0,
  0x0,
  0x8500a62600a6268529000085a529a94225a741a83d00aa3e00a626aa3e29a74100aa3ea529a942a74125a83dab8539,
  0x8500a726000000000041999d003da7263a852900a82a000000aba5419d42a82aa93d3a85a6292500000041aaa93d3ea7262900003d00a93dab9d42a541a82aa62925000041003e00009dac41aaa93da7263e2900ad42a54100003dad42a541a82a3ea629258539,
  0x3d2985390000008539a52925,
  0x8539,
  0x85008d2900a62900a62900a899a6298500aa3e8d422500a525000000a799859aa525aa8d3e410000410000a6252900ab9900aa8da629ab99254200aca7999aa525413ead8539a93d,
  0x8529000000a6262985390000850000a72a8539a52925,
  0x39,
  0x0,
  0x912900a6290000a6293d00a73d914225000091a52541,
  0x9d003d00a529009d00a5293d25,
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
  0xa83da74100a942a741a83d2500a626a741a83da52529,
  0xa6262900a72aa52925,
  0x25,
  0x0,
  0xa99900a629a999254200aaa7999aa525413ea83d,
  0xa52925,
  0x0,
  0x0,
  0x91422500a6913d00003da52541] = true := by decide +kernel

theorem verified8_76 : Complete ledger (pack8_76.zip asks8_76) :=
    (severalTenRequests k8_76_0
    (endOf ledger))
end DFlat.Cartwheel

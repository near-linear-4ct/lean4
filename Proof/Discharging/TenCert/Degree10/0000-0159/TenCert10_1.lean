import TenMask
import DFlat.Cartwheel.AllWords10
import NineAsksPack10_0
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack10_1.zip asks10_1).drop 0) [0xc9] = true :=
  by decide +kernel

private theorem part1 : Tree.checks ((pack10_1.zip asks10_1).drop 1) [0xc9] = true :=
  by decide +kernel

private theorem part2 : Tree.checks ((pack10_1.zip asks10_1).drop 2) [0xc9] = true :=
  by decide +kernel

private theorem part3 : Tree.checks ((pack10_1.zip asks10_1).drop 3) [0xc9] = true :=
  by decide +kernel

private theorem part4 : Tree.checks ((pack10_1.zip asks10_1).drop 4) [0xc9] = true :=
  by decide +kernel

private theorem part5 : Tree.checks ((pack10_1.zip asks10_1).drop 5) [0xc9] = true :=
  by decide +kernel

private theorem part6 : Tree.checks ((pack10_1.zip asks10_1).drop 6) [0xc9] = true :=
  by decide +kernel

private theorem part7 : Tree.checks ((pack10_1.zip asks10_1).drop 7) [0xc9] = true :=
  by decide +kernel

private theorem part8 : Tree.checks ((pack10_1.zip asks10_1).drop 8) [0xc9] = true :=
  by decide +kernel

private theorem part9 : Tree.checks ((pack10_1.zip asks10_1).drop 9) [0xc9] = true :=
  by decide +kernel

private theorem part10 : Tree.checks ((pack10_1.zip asks10_1).drop 10) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [895]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack10_1.zip asks10_1).drop 11) [0xc9] = true :=
  by decide +kernel

private theorem part12 : Tree.checks ((pack10_1.zip asks10_1).drop 12) [0xc9] = true :=
  by decide +kernel

private theorem part13 : Tree.checks ((pack10_1.zip asks10_1).drop 13) [0xc9] = true :=
  by decide +kernel

private theorem part14 : Tree.checks ((pack10_1.zip asks10_1).drop 14) [0xc9] = true :=
  by decide +kernel

private theorem part15 : Tree.checks ((pack10_1.zip asks10_1).drop 15) [0xc9] = true :=
  by decide +kernel

private theorem part16 : Tree.checks ((pack10_1.zip asks10_1).drop 16) [0xc9] = true :=
  by decide +kernel

private theorem part17 : Tree.checks ((pack10_1.zip asks10_1).drop 17) [0xc9] = true :=
  by decide +kernel

private theorem part18 : Tree.checks ((pack10_1.zip asks10_1).drop 18) [0xc9] = true :=
  by decide +kernel

private theorem part19 : Tree.checks ((pack10_1.zip asks10_1).drop 19) [0xc9] = true :=
  by decide +kernel

private theorem part20 : Tree.checks ((pack10_1.zip asks10_1).drop 20) [0xc9] = true :=
  by decide +kernel

private theorem part21 : Tree.checks ((pack10_1.zip asks10_1).drop 21) [0xc9] = true :=
  by decide +kernel

private theorem part22 : Tree.checks ((pack10_1.zip asks10_1).drop 22) [0xc9] = true :=
  by decide +kernel

private theorem part23 : Tree.checks ((pack10_1.zip asks10_1).drop 23) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [511]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack10_1.zip asks10_1).drop 24) [0xc9] = true :=
  by decide +kernel

private theorem part25 : Tree.checks ((pack10_1.zip asks10_1).drop 25) [0xc9] = true :=
  by decide +kernel

private theorem part26 : Tree.checks ((pack10_1.zip asks10_1).drop 26) [0xc9] = true :=
  by decide +kernel

private theorem part27 : Tree.checks ((pack10_1.zip asks10_1).drop 27) [0xc9] = true :=
  by decide +kernel

private theorem part28 : Tree.checks ((pack10_1.zip asks10_1).drop 28) [0xc9] = true :=
  by decide +kernel

private theorem part29 : Tree.checks ((pack10_1.zip asks10_1).drop 29) [0xc9] = true :=
  by decide +kernel

private theorem part30 : Tree.checks ((pack10_1.zip asks10_1).drop 30) [0xd13a3d0000cc2e51cf36390000000000d73da94642000000d73d4200d3b500d49d00d3b5d49dca393ed73d42a94649d6454a350000000000d3b53900d49d00d3b5d49dd2393e42a94649d64500d7420000d74200d3b5d742a94649d6453dcd2e3100ce32c9310000000000d3b5d49d42a94649d645d03a3500d74200d74200d74200d49dd3b5d742a94649d6453d0000000000d49dcb3da946420000cb3d420000d23ecb3d4200d49dd3b500d3b5d49dd23ecb3d42a94649d6454a392dd541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [799, 831, 703, 703, 831, 959, 575, 703, 639, 703, 639, 831, 703, 959, 703, 847, 911, 687, 831, 687, 995, 830, 703, 830, 703, 862, 926, 830, 926, 702, 831, 702, 862, 926, 830, 702, 703, 830, 702, 703, 639, 703, 639, 1016, 1016, 1010, 995]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack10_1.zip asks10_1).drop 31) [0xcac135c9312ecc2d52cb51] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [510, 509, 511, 511]) (by decide +kernel))

theorem certified10_1 : Tree.Certified (pack10_1.zip asks10_1) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

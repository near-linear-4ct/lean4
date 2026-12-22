import TenMask
import DFlat.Cartwheel.AllWords10
import NineAsksPack10_0
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack10_0.zip asks10_0).drop 0) [0xc9] = true :=
  by decide +kernel

private theorem part1 : Tree.checks ((pack10_0.zip asks10_0).drop 1) [0xc9] = true :=
  by decide +kernel

private theorem part2 : Tree.checks ((pack10_0.zip asks10_0).drop 2) [0xc9] = true :=
  by decide +kernel

private theorem part3 : Tree.checks ((pack10_0.zip asks10_0).drop 3) [0xc9] = true :=
  by decide +kernel

private theorem part4 : Tree.checks ((pack10_0.zip asks10_0).drop 4) [0xc9] = true :=
  by decide +kernel

private theorem part5 : Tree.checks ((pack10_0.zip asks10_0).drop 5) [0xc9] = true :=
  by decide +kernel

private theorem part6 : Tree.checks ((pack10_0.zip asks10_0).drop 6) [0xc9] = true :=
  by decide +kernel

private theorem part7 : Tree.checks ((pack10_0.zip asks10_0).drop 7) [0xc9] = true :=
  by decide +kernel

private theorem part8 : Tree.checks ((pack10_0.zip asks10_0).drop 8) [0xc9] = true :=
  by decide +kernel

private theorem part9 : Tree.checks ((pack10_0.zip asks10_0).drop 9) [0xc9] = true :=
  by decide +kernel

private theorem part10 : Tree.checks ((pack10_0.zip asks10_0).drop 10) [0xc9] = true :=
  by decide +kernel

private theorem part11 : Tree.checks ((pack10_0.zip asks10_0).drop 11) [0xc9] = true :=
  by decide +kernel

private theorem part12 : Tree.checks ((pack10_0.zip asks10_0).drop 12) [0xc9] = true :=
  by decide +kernel

private theorem part13 : Tree.checks ((pack10_0.zip asks10_0).drop 13) [0xc9] = true :=
  by decide +kernel

private theorem part14 : Tree.checks ((pack10_0.zip asks10_0).drop 14) [0xc9] = true :=
  by decide +kernel

private theorem part15 : Tree.checks ((pack10_0.zip asks10_0).drop 15) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [511]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack10_0.zip asks10_0).drop 16) [0xc9] = true :=
  by decide +kernel

private theorem part17 : Tree.checks ((pack10_0.zip asks10_0).drop 17) [0xc9] = true :=
  by decide +kernel

private theorem part18 : Tree.checks ((pack10_0.zip asks10_0).drop 18) [0xc9] = true :=
  by decide +kernel

private theorem part19 : Tree.checks ((pack10_0.zip asks10_0).drop 19) [0xc9] = true :=
  by decide +kernel

private theorem part20 : Tree.checks ((pack10_0.zip asks10_0).drop 20) [0xc9] = true :=
  by decide +kernel

private theorem part21 : Tree.checks ((pack10_0.zip asks10_0).drop 21) [0xc9] = true :=
  by decide +kernel

private theorem part22 : Tree.checks ((pack10_0.zip asks10_0).drop 22) [0xc9] = true :=
  by decide +kernel

private theorem part23 : Tree.checks ((pack10_0.zip asks10_0).drop 23) [0xc9] = true :=
  by decide +kernel

private theorem part24 : Tree.checks ((pack10_0.zip asks10_0).drop 24) [0xc9] = true :=
  by decide +kernel

private theorem part25 : Tree.checks ((pack10_0.zip asks10_0).drop 25) [0xc9] = true :=
  by decide +kernel

private theorem part26 : Tree.checks ((pack10_0.zip asks10_0).drop 26) [0xc9] = true :=
  by decide +kernel

private theorem part27 : Tree.checks ((pack10_0.zip asks10_0).drop 27) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [511]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack10_0.zip asks10_0).drop 28) [0xc9] = true :=
  by decide +kernel

private theorem part29 : Tree.checks ((pack10_0.zip asks10_0).drop 29) [0xc9] = true :=
  by decide +kernel

private theorem part30 : Tree.checks ((pack10_0.zip asks10_0).drop 30) [0xc9] = true :=
  by decide +kernel

private theorem part31 : Tree.checks ((pack10_0.zip asks10_0).drop 31) [0xc9] = true :=
  by decide +kernel

theorem certified10_0 : Tree.Certified (pack10_0.zip asks10_0) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

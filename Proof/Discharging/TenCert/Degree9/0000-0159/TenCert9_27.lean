import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_0
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_27.zip asks9_27).drop 0) [0xc9] = true :=
  by decide +kernel

private theorem part1 : Tree.checks ((pack9_27.zip asks9_27).drop 1) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_27.zip asks9_27).drop 2) [0xc9] = true :=
  by decide +kernel

private theorem part3 : Tree.checks ((pack9_27.zip asks9_27).drop 3) [0xc9] = true :=
  by decide +kernel

private theorem part4 : Tree.checks ((pack9_27.zip asks9_27).drop 4) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_27.zip asks9_27).drop 5) [0xc9] = true :=
  by decide +kernel

private theorem part6 : Tree.checks ((pack9_27.zip asks9_27).drop 6) [0xc9] = true :=
  by decide +kernel

private theorem part7 : Tree.checks ((pack9_27.zip asks9_27).drop 7) [0xc9] = true :=
  by decide +kernel

private theorem part8 : Tree.checks ((pack9_27.zip asks9_27).drop 8) [0xc9] = true :=
  by decide +kernel

private theorem part9 : Tree.checks ((pack9_27.zip asks9_27).drop 9) [0xc9] = true :=
  by decide +kernel

private theorem part10 : Tree.checks ((pack9_27.zip asks9_27).drop 10) [0xc9] = true :=
  by decide +kernel

private theorem part11 : Tree.checks ((pack9_27.zip asks9_27).drop 11) [0xc9] = true :=
  by decide +kernel

private theorem part12 : Tree.checks ((pack9_27.zip asks9_27).drop 12) [0xc9] = true :=
  by decide +kernel

private theorem part13 : Tree.checks ((pack9_27.zip asks9_27).drop 13) [0xc9] = true :=
  by decide +kernel

private theorem part14 : Tree.checks ((pack9_27.zip asks9_27).drop 14) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_27.zip asks9_27).drop 15) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_27.zip asks9_27).drop 16) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_27.zip asks9_27).drop 17) [0xc9] = true :=
  by decide +kernel

private theorem part18 : Tree.checks ((pack9_27.zip asks9_27).drop 18) [0xc9] = true :=
  by decide +kernel

private theorem part19 : Tree.checks ((pack9_27.zip asks9_27).drop 19) [0xc9] = true :=
  by decide +kernel

private theorem part20 : Tree.checks ((pack9_27.zip asks9_27).drop 20) [0xc9] = true :=
  by decide +kernel

private theorem part21 : Tree.checks ((pack9_27.zip asks9_27).drop 21) [0xc9] = true :=
  by decide +kernel

private theorem part22 : Tree.checks ((pack9_27.zip asks9_27).drop 22) [0xc9] = true :=
  by decide +kernel

private theorem part23 : Tree.checks ((pack9_27.zip asks9_27).drop 23) [0xc9] = true :=
  by decide +kernel

private theorem part24 : Tree.checks ((pack9_27.zip asks9_27).drop 24) [0xc9] = true :=
  by decide +kernel

private theorem part25 : Tree.checks ((pack9_27.zip asks9_27).drop 25) [0xc9] = true :=
  by decide +kernel

private theorem part26 : Tree.checks ((pack9_27.zip asks9_27).drop 26) [0xc9] = true :=
  by decide +kernel

private theorem part27 : Tree.checks ((pack9_27.zip asks9_27).drop 27) [0xc9] = true :=
  by decide +kernel

private theorem part28 : Tree.checks ((pack9_27.zip asks9_27).drop 28) [0xc9] = true :=
  by decide +kernel

private theorem part29 : Tree.checks ((pack9_27.zip asks9_27).drop 29) [0xc9] = true :=
  by decide +kernel

private theorem part30 : Tree.checks ((pack9_27.zip asks9_27).drop 30) [0xcf3689713200000000d5363a71cc2e8929000000d03e3a89000000cb2ac92942a1000000cb2ac92942a100cb2ac92900cb2ac92900ce71cb2ac92942a13e00cb2ac92900cb2ac92900d536cb2ac92942a1d03e3a89322d000000d03e3a890000000000cd7142a13e000000d53642a1d03e3a8929ca2d31d335d139d23dd441] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [263, 279, 279, 327, 263, 263, 263, 263, 278, 326, 263, 262, 278, 278, 326, 262, 262, 262, 263, 263, 262, 263, 263, 279, 327, 279, 327, 327, 327, 263, 326, 263, 323, 339]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_27.zip asks9_27).drop 31) [0x31cb35c939ca3dcc41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [343, 343]) (by decide +kernel))

theorem certified9_27 : Tree.Certified (pack9_27.zip asks9_27) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

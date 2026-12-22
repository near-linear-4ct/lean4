import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_0
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_25.zip asks9_25).drop 0) [0xc9] = true :=
  by decide +kernel

private theorem part1 : Tree.checks ((pack9_25.zip asks9_25).drop 1) [0x8d3d42000000000045cc4ac949312900cb2aca292d0000000045cc4ac949312900cb2aca292d8d3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [478, 223, 223, 471, 478, 478, 223, 223, 471, 478, 351, 351, 351, 383, 383]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_25.zip asks9_25).drop 2) [0xca2d00008d0000004500428d3d31cb41294a00c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 479, 383, 383, 479, 479, 479, 503, 255, 255]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_25.zip asks9_25).drop 3) [0xcc2e0000cc2e002ab100000000003e41cdada1002a00cc2e002aa5b145493100008d000000428d3d00000000a10000ad4500413e8d0000b100490000ad0000b10049a5450000450000b100490000a5000000a5c9494ab145428d3d312900008d000000428d3dcb2aca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [478, 382, 478, 478, 479, 223, 223, 255, 223, 127, 223, 223, 255, 383, 383, 223, 223, 255, 351, 351, 223, 223, 255, 479, 351, 351, 351, 383, 479, 479, 471, 375, 471, 471, 479, 254, 508, 254, 382, 479, 383, 127, 254, 254, 508, 255, 508, 502]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_25.zip asks9_25).drop 4) [0xcb294acc49c945ca41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 191]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_25.zip asks9_25).drop 5) [0x8d95cb45420000cd46cc493100cd46cc49ca2a2d00ce4ac94929cb4541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 191, 191, 438, 415, 415, 319, 319]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_25.zip asks9_25).drop 6) [0xcd4146cc454900cd41cc4529000000000000ca95a14246294acd41cc4500000000c92942a146cd41cc4549310000000000cbad4a00c92949a146cd41cc45422d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 319, 255, 447, 383, 447, 191, 447, 447, 383, 319, 447, 383, 383, 191, 255, 439, 191, 255, 501]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_25.zip asks9_25).drop 7) [0xc94500ca4a29cb49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_25.zip asks9_25).drop 8) [0xc9] = true :=
  by decide +kernel

private theorem part9 : Tree.checks ((pack9_25.zip asks9_25).drop 9) [0xcb454200ca2ecc494131000000c92ab1cb4542000049ce46cb45c92a412d000000cdcc49b14acb454200ce46cd4acb45cc494129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 159, 191, 287, 222, 223, 414, 191, 287, 476, 414, 287, 470]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_25.zip asks9_25).drop 10) [0xc9] = true :=
  by decide +kernel

private theorem part11 : Tree.checks ((pack9_25.zip asks9_25).drop 11) [0xc945ca41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_25.zip asks9_25).drop 12) [0xc94541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_25.zip asks9_25).drop 13) [0xc9] = true :=
  by decide +kernel

private theorem part14 : Tree.checks ((pack9_25.zip asks9_25).drop 14) [0xcb454200ca2ecc494131000000c92ab1cb4542000049ce46cb45c92a412d000000cdcc49b14acb454200ce46cd4acb45cc494129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 191, 255, 319, 254, 255, 446, 255, 319, 508, 446, 319, 502]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_25.zip asks9_25).drop 15) [0xc941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_25.zip asks9_25).drop 16) [0xc9] = true :=
  by decide +kernel

private theorem part17 : Tree.checks ((pack9_25.zip asks9_25).drop 17) [0xc9] = true :=
  by decide +kernel

private theorem part18 : Tree.checks ((pack9_25.zip asks9_25).drop 18) [0xc9] = true :=
  by decide +kernel

private theorem part19 : Tree.checks ((pack9_25.zip asks9_25).drop 19) [0xc9] = true :=
  by decide +kernel

private theorem part20 : Tree.checks ((pack9_25.zip asks9_25).drop 20) [0xc9] = true :=
  by decide +kernel

private theorem part21 : Tree.checks ((pack9_25.zip asks9_25).drop 21) [0xc9] = true :=
  by decide +kernel

private theorem part22 : Tree.checks ((pack9_25.zip asks9_25).drop 22) [0xc9] = true :=
  by decide +kernel

private theorem part23 : Tree.checks ((pack9_25.zip asks9_25).drop 23) [0xc9] = true :=
  by decide +kernel

private theorem part24 : Tree.checks ((pack9_25.zip asks9_25).drop 24) [0xc9] = true :=
  by decide +kernel

private theorem part25 : Tree.checks ((pack9_25.zip asks9_25).drop 25) [0xc9] = true :=
  by decide +kernel

private theorem part26 : Tree.checks ((pack9_25.zip asks9_25).drop 26) [0xc9] = true :=
  by decide +kernel

private theorem part27 : Tree.checks ((pack9_25.zip asks9_25).drop 27) [0xc9] = true :=
  by decide +kernel

private theorem part28 : Tree.checks ((pack9_25.zip asks9_25).drop 28) [0xc9] = true :=
  by decide +kernel

private theorem part29 : Tree.checks ((pack9_25.zip asks9_25).drop 29) [0xc9] = true :=
  by decide +kernel

private theorem part30 : Tree.checks ((pack9_25.zip asks9_25).drop 30) [0xc9] = true :=
  by decide +kernel

private theorem part31 : Tree.checks ((pack9_25.zip asks9_25).drop 31) [0xc9] = true :=
  by decide +kernel

theorem certified9_25 : Tree.Certified (pack9_25.zip asks9_25) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

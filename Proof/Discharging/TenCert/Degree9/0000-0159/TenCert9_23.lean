import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_0
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_23.zip asks9_23).drop 0) [0xca2d00008d0000004500428d3d31cb41294a00c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [239, 463, 367, 367, 463, 463, 479, 487, 239, 255]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_23.zip asks9_23).drop 1) [0xcc2e0000cc2e002ab100000000003e41cdada1002a00cc2e002aa5b145493100008d000000428d3d00000000a10000ad4500413e8d0000b100490000ad0000b10049a5450000450000b100490000a5000000a5c9494ab145428d3d312900008d000000428d3dcb2aca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [462, 366, 462, 462, 463, 207, 207, 223, 207, 95, 207, 207, 223, 367, 383, 207, 207, 223, 335, 335, 207, 207, 223, 463, 335, 335, 335, 351, 479, 463, 455, 359, 455, 455, 463, 238, 492, 238, 366, 479, 367, 111, 238, 238, 492, 239, 492, 486]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_23.zip asks9_23).drop 2) [0xcb294acc49c945ca41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [175, 191]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_23.zip asks9_23).drop 3) [0x8d95cb45420000cd46cc493100cd46cc49ca2a2d00ce4ac94929cb4541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [175, 175, 175, 422, 399, 399, 303, 303]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_23.zip asks9_23).drop 4) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_23.zip asks9_23).drop 5) [0xcd4146cc454900cd41cc4529000000000000ca95a14246294acd41cc4500000000c92942a146cd41cc4549310000000000cbad4a00c92949a146cd41cc45422d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [175, 303, 127, 431, 319, 431, 175, 319, 191, 127, 303, 191, 319, 127, 175, 127, 423, 175, 127, 485]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_23.zip asks9_23).drop 6) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_23.zip asks9_23).drop 7) [0xc94500ca4a29cb49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [239, 239]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_23.zip asks9_23).drop 8) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_23.zip asks9_23).drop 9) [0xc9] = true :=
  by decide +kernel

private theorem part10 : Tree.checks ((pack9_23.zip asks9_23).drop 10) [0xcb454200ca2ecc494131000000c92ab1cb4542000049ce46cb45c92a412d000000cdcc49b14acb454200ce46cd4acb45cc494129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 143, 159, 271, 206, 207, 398, 159, 271, 460, 398, 271, 454]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_23.zip asks9_23).drop 11) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_23.zip asks9_23).drop 12) [0xc9] = true :=
  by decide +kernel

private theorem part13 : Tree.checks ((pack9_23.zip asks9_23).drop 13) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_23.zip asks9_23).drop 14) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_23.zip asks9_23).drop 15) [0xc945ca41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_23.zip asks9_23).drop 16) [0xc94541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 431]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_23.zip asks9_23).drop 17) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_23.zip asks9_23).drop 18) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_23.zip asks9_23).drop 19) [0xc9] = true :=
  by decide +kernel

private theorem part20 : Tree.checks ((pack9_23.zip asks9_23).drop 20) [0xcb454200ca2ecc494131000000c92ab1cb4542000049ce46cb45c92a412d000000cdcc49b14acb454200ce46cd4acb45cc494129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 175, 191, 303, 238, 239, 430, 191, 303, 492, 430, 303, 486]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_23.zip asks9_23).drop 21) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_23.zip asks9_23).drop 22) [0xc941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_23.zip asks9_23).drop 23) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_23.zip asks9_23).drop 24) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_23.zip asks9_23).drop 25) [0xc9] = true :=
  by decide +kernel

private theorem part26 : Tree.checks ((pack9_23.zip asks9_23).drop 26) [0xc9] = true :=
  by decide +kernel

private theorem part27 : Tree.checks ((pack9_23.zip asks9_23).drop 27) [0xc9] = true :=
  by decide +kernel

private theorem part28 : Tree.checks ((pack9_23.zip asks9_23).drop 28) [0xc9] = true :=
  by decide +kernel

private theorem part29 : Tree.checks ((pack9_23.zip asks9_23).drop 29) [0xc9] = true :=
  by decide +kernel

private theorem part30 : Tree.checks ((pack9_23.zip asks9_23).drop 30) [0xd73e42310000d73e420000d03e39c94900d6a1d73e42312900cd2aca2900d6a1d73e422d0000ce2e00d8b1d3454931000045da4ac9490000a100d9ad45da4ac949312900cf32cb31cd2aca292dd5423d0000ce2e00d8b1d3454931000045da4ac949000000d2a1ad460000a1da4ab1d445c949312900cf32cb31cd2aca292dd13ecc3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [342, 95, 95, 95, 127, 127, 87, 87, 94, 348, 342, 374, 127, 127, 127, 119, 119, 126, 380, 374, 287, 350, 287, 287, 287, 343, 343, 350, 350, 342]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_23.zip asks9_23).drop 31) [0xca423d00c93d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 383, 383]) (by decide +kernel))

theorem certified9_23 : Tree.Certified (pack9_23.zip asks9_23) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

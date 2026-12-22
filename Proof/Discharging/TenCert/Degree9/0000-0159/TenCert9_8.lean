import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_0
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_8.zip asks9_8).drop 0) [0xca2a2dc92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [478, 478, 255]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_8.zip asks9_8).drop 1) [0xcf4ace4546cb2e29000000ca2ac929d0ad4ace45462d000000d0ad4acc324600000000009941a100d0adca2a4ace45462d00000000009941a1cf4ace4546293500000000009941a100d12acf29d0ad4ace454631cd49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [94, 31, 31, 191, 95, 95, 31, 31, 191, 95, 95, 94, 31, 31, 191, 95, 127, 472, 472, 127, 79, 79, 95, 79, 95, 457]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_8.zip asks9_8).drop 2) [0xca2a2d0000cb3631000000000099a1ad46000045cc4ab1c9493529] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 223, 415, 415, 223, 255, 255, 463, 463, 478, 478]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_8.zip asks9_8).drop 3) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_8.zip asks9_8).drop 4) [0xc9] = true :=
  by decide +kernel

private theorem part5 : Tree.checks ((pack9_8.zip asks9_8).drop 5) [0xd0493500cd2ed0493100ca310000000000b1ad46d0494135cb2a2d00cc2ec92d00cf45d14ad049ce36310000adcf45d14ad0493529] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 255, 207, 459, 222, 222, 222, 223, 414, 462, 476, 476, 459]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_8.zip asks9_8).drop 6) [0xc92a4acb45462d0000cc4acb45462935000000cdad4acb454631ca49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [351, 127, 383, 127, 383, 223, 127, 255, 477, 463]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_8.zip asks9_8).drop 7) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_8.zip asks9_8).drop 8) [0xc9] = true :=
  by decide +kernel

private theorem part9 : Tree.checks ((pack9_8.zip asks9_8).drop 9) [0xc92a2d0000ca363100cb45cd4acc493529] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 463, 463, 478, 478]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_8.zip asks9_8).drop 10) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_8.zip asks9_8).drop 11) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_8.zip asks9_8).drop 12) [0xc9] = true :=
  by decide +kernel

private theorem part13 : Tree.checks ((pack9_8.zip asks9_8).drop 13) [0x45b1add34900004500d24500004ad245b1cf32add349350000ce2eb1d24500d24500d64ad245b1ce2eadd3493100d245d34900004500d64ad245add349b1ca310000d546add245d34900d64ad24500d546d64ad245add349b135cc2a2d0000add245d44ad349cd2ec92d0000d546add245d44ad349d0363100cd2ecf32c92dcb3100d546add245d44ad34935290000cf32350000ce2ed546ad31d34900d64ad846d349b100cc2a00d13dcc2ad546add34900d64ad349d846cc2ab12d0000d0363100d84635d13d00d13dd546add4d349d4d349b14a29d24542d741] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [63, 63, 47, 47, 190, 62, 190, 190, 188, 190, 184, 169, 63, 59, 63, 47, 43, 47, 63, 62, 62, 63, 46, 46, 46, 46, 60, 60, 60, 63, 56, 57, 57, 60, 60, 40, 40, 40, 41]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_8.zip asks9_8).drop 14) [0xd141d245493500d14100d042d141d24945310000c94945cd2e00d14100d042d141c94945ce36310000cf423dd14100d042d141c94945352900cb3100cc2aca2935d14100d042d141d249452d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [63, 190, 175, 63, 63, 63, 63, 175, 235, 235, 63, 190, 190, 252, 234]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_8.zip asks9_8).drop 15) [0xca32350000cd4542ce413100c92e0000cd4542ce41cb36310000cc3dcd4542ce4135290000cc3dcd4542ce412d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [319, 319, 319, 319, 431, 319, 491, 446, 319, 506, 491]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_8.zip asks9_8).drop 16) [0xc9] = true :=
  by decide +kernel

private theorem part17 : Tree.checks ((pack9_8.zip asks9_8).drop 17) [0xcd2a2d0000d03631000045d54ac9493529000000cc2a49350000cf2e00d2b1d345493d310000cb3100000000004546b1ad00d2b1d34549353dcd2a2d0000d0363100d54ac9493500ce2eca2d00d54ac949d03631000045d54ac949353d29d4a142d141] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [63, 63, 47, 299, 63, 303, 303, 63, 62, 62, 63, 62, 62, 302, 318, 63, 316, 318, 316, 316, 299, 63, 63, 303, 303, 318, 318]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_8.zip asks9_8).drop 18) [0xc941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_8.zip asks9_8).drop 19) [0xcf363100cd2ece32cb31d341352900ca3100cc2ac929d341352d00d2add42ad1294ad049] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [254, 254, 239, 251, 239, 239, 254]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_8.zip asks9_8).drop 20) [0xcc2a490000b10000a545d03200d2b100d2b145d032cc2a493500000046b10000b10000b1a545cf2e00000000d4a14146a5d2b10000d441a10000d4a141a5d2b1454931000049000046d249b100004100d249b10000add441a145cb3100000000d4a14146a500000000d4a14146a5490000d5ad4a000000d4a141a546d249b1000000494100000000ad41a5d249b10000d249b1000000a500d249b142add441a14535cd2a2d0000d34ab1c94900000049000049a5d3c949b14a45ce2eca2d00000000d4a14146a500d34ab1c9490000a50000d441a1c9490000d4a141c949a5d3c949b14a45d136310000d4a141000000a1410000a10000d6a2add4a14146a500000000d4a14146a5d34ab1c949000000d441a6a10000ad0000add4a141a50000d441a1c9490000a10000d6a2add4a141c949a5d3c949b14a453529] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 255, 255, 127, 127, 255, 255, 127, 127, 127, 127, 127, 127, 127, 127, 127, 111, 111, 127, 127, 239, 239, 239, 111, 111, 239, 239, 235, 235, 235, 235, 235, 239, 235, 126, 126, 126, 382, 126, 127, 126, 126, 126, 127, 126, 126, 126, 126, 126, 254, 254, 255, 126, 126, 254, 254, 126, 126, 254, 254, 366, 366, 238, 110, 111, 238, 238, 238, 238, 126, 126, 127, 127, 126, 126, 254, 254, 252, 252, 252, 252, 252, 252, 252, 248, 249, 248, 248, 248, 249, 488, 488]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_8.zip asks9_8).drop 21) [0xc9] = true :=
  by decide +kernel

private theorem part22 : Tree.checks ((pack9_8.zip asks9_8).drop 22) [0xd349350000cd2eadd3493100ca3100004900000045add349b135cb2a2d00cc2ec92d000045d44ad349ce363100d045d44ad349352900000000adb1d34935000000004aadd349b1310000490000add349d295cb2ab12d00000049d1d349b14ad29529d04542cf41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [63, 63, 63, 62, 191, 191, 191, 190, 191, 191, 190, 188, 191, 191, 426, 63, 47, 63, 299, 62, 62, 63, 62, 62, 302, 316, 63, 316, 299]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_8.zip asks9_8).drop 23) [0xca4945c941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_8.zip asks9_8).drop 24) [0xd041cd4500ce4ad041cd45cb2e290000000000cfada142c929464ad041cd452d000000cfad464ad041cd450000000000ca2acfad4aa14642d041cd452d00ce4ad041cd4529350000000000d12acfada14246ce294ad041cd4531cc49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [63, 191, 319, 127, 63, 63, 63, 63, 191, 127, 319, 61, 127, 63, 47, 191, 319, 63, 63, 63, 171]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_8.zip asks9_8).drop 25) [0xcc2a4935000000d19545a100cf2e00d5a1d345494131000000d19545a100cb31000000d6add349a245d5a13541cd2a2d00ce2eca2d000000d19545a100000000d4b14ac949a245d5a141d03631000000d295a24500d1950000d6add4b14ac949d19545a10000d44ac949b10000d4b14ac9490000d6add4b14ac949a245d5a141352942] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 191, 255, 255, 191, 255, 127, 319, 319, 447, 447, 239, 255, 431, 431, 367, 431, 431, 491, 254, 446, 446, 494, 382, 446, 446, 446, 508, 382, 446, 446, 508, 508, 491, 383]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_8.zip asks9_8).drop 26) [0xca294ac949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_8.zip asks9_8).drop 27) [0xca2a2d0000cb363100000000b10049a1410000ccb1c9494aa53529] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 255, 255, 383, 383, 495, 495, 510, 510]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_8.zip asks9_8).drop 28) [0xc9] = true :=
  by decide +kernel

private theorem part29 : Tree.checks ((pack9_8.zip asks9_8).drop 29) [0xd349000099000000994641ce32d349350000cd2eadd34900000000004aadd349b1d045429900000000b1ad46cd2ed349d499413100ca3100004900000045add349b13500000000004aadd349b1d04542990000004500d04500d045b1ad46d349d49941cb2a2d00cc2ec92d000045d54ad349cf363100d045d54ad349350000cf3631000045d54ad349350000add5d349d2d349b14ad0454299000045d54acc2ec92d00d045d54acf363100d146d045d54a35d349d4994129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 175, 171, 175, 191, 255, 191, 191, 431, 431, 191, 175, 191, 427, 190, 190, 190, 190, 190, 190, 191, 191, 190, 446, 190, 190, 191, 190, 190, 430, 188, 188, 188, 189, 190, 191, 191, 190, 446, 444, 191, 440, 440, 249, 440, 441, 488]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_8.zip asks9_8).drop 30) [0xca2a2dc92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [510, 510, 255]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_8.zip asks9_8).drop 31) [0xcf4ace4546cb2e29000000ca2ac929d0ad4ace45462d000000d0ad4acc324600000000009941a100d0adca2a4ace45462d00000000009941a1cf4ace4546293500000000009941a100d12acf29d0ad4ace454631cd49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [126, 63, 63, 191, 127, 127, 63, 63, 191, 127, 127, 126, 63, 63, 191, 127, 127, 504, 504, 127, 111, 111, 127, 111, 127, 489]) (by decide +kernel))

theorem certified9_8 : Tree.Certified (pack9_8.zip asks9_8) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

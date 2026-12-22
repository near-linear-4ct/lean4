import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_1
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_59.zip asks9_59).drop 0) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_59.zip asks9_59).drop 1) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_59.zip asks9_59).drop 2) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [487]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_59.zip asks9_59).drop 3) [0x49ca45c941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [183, 183]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_59.zip asks9_59).drop 4) [0xcc45423d00ca2a412d00000000cc4542393d000000cd4ac949393dcb454129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 431, 439, 439, 319, 431, 439, 502, 439, 319, 439, 499]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_59.zip asks9_59).drop 5) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_59.zip asks9_59).drop 6) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_59.zip asks9_59).drop 7) [0xc9] = true :=
  by decide +kernel

private theorem part8 : Tree.checks ((pack9_59.zip asks9_59).drop 8) [0xca2a2d00cd46cb45cc49293e4100c9413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [471, 247, 502, 499, 479, 351]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_59.zip asks9_59).drop 9) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_59.zip asks9_59).drop 10) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_59.zip asks9_59).drop 11) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_59.zip asks9_59).drop 12) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_59.zip asks9_59).drop 13) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_59.zip asks9_59).drop 14) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_59.zip asks9_59).drop 15) [0xca45c941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [439]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_59.zip asks9_59).drop 16) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_59.zip asks9_59).drop 17) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_59.zip asks9_59).drop 18) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_59.zip asks9_59).drop 19) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_59.zip asks9_59).drop 20) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_59.zip asks9_59).drop 21) [0xc9] = true :=
  by decide +kernel

private theorem part22 : Tree.checks ((pack9_59.zip asks9_59).drop 22) [0xdc45420000d145420000004ad145addd49000000add449b1cf95d145423e390000ce95db4542ca393d00d546d349d24500d546d349d1450000b1d5d14546d3493e3900d546d349cd3aca39d2453d4100cb2a00cb2a0000d03eb1cb2a95dc454200cb2a000000000049ad95b1cb2ad145420000d44900004ad449adb1d145cb2a0000d44900004ad449adb1cb2acf95d145423e39da3dd8412d0000000045d6c9494a3e3a0000cc353a0000d6c949b14ad03e95dc4542d741000045d6c9494a0000d6c949b1000049d6c949b1954ad1454200000000cf95b146add6c949d6c949b14ad1453ed74139d93d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [63, 191, 255, 191, 191, 191, 63, 191, 63, 191, 175, 191, 271, 287, 47, 63, 303, 303, 62, 63, 63, 62, 62, 63, 63, 62, 190, 190, 190, 318, 191, 318, 430, 175, 302, 302, 171, 250, 251, 187, 171, 314, 314, 58, 63, 59, 58, 63, 59, 442, 315, 426, 299]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_59.zip asks9_59).drop 23) [0xcb423ecc414539cd3dca2a2dc92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [319, 447, 254, 494, 506, 255]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_59.zip asks9_59).drop 24) [0xcead2da14600000000d73acd953ea146294a00000000d2ad953e2d000000d73a00d6a2caad953e4a29d4a14542d341d049000000000000ceada1464a423e0000d4a1d53e4245d3410000000000c92a4a00cc9500ceadc92a4aa146423e00d53e00d4a1d53e4245d3412d0000d13e4a00d53e4500000000cbada1464a000000cc9546a1d14a3e0000caad4ad4a1d53e4542d34129d04939cf3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [319, 191, 127, 127, 127, 319, 191, 319, 127, 319, 319, 127, 63, 319, 126, 127, 191, 127, 127, 63, 63, 63, 315, 122, 187, 127, 123, 63, 63, 303, 287, 303, 175, 47, 47, 63, 171, 287, 303, 175, 63, 47, 171, 191, 127, 63, 303]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_59.zip asks9_59).drop 25) [0xd1953e0000cfa1d13e954142390000cc3aca39423dcb2a2d00000000d3a1953e0000d23ecfa19541420000000000d6a245d5a196d1953e0000ce45a1d93e0000d4a245cfa1d13e9541423900000000000000d7b2add8b14ac9499645a100d096cd9541cc3aca39423d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [367, 239, 255, 239, 383, 431, 431, 383, 447, 447, 319, 319, 319, 319, 383, 319, 383, 431, 367, 431, 367, 319, 383, 494, 383, 446, 382, 382, 319, 383, 494, 506]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_59.zip asks9_59).drop 26) [0xca2a2d00cc4a29ce493e39000000cb3a4a29cd49c9393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 255, 191, 255, 255, 251, 447, 431]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_59.zip asks9_59).drop 27) [0xcea64549b1a1410000a10000a141a5cb2a2d000000000000cea6454ab1c949a14100000000000045b1c9494a009542a10000b100490045cda141a5293e390000cb2a2d00cc3a29ca393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 446, 443, 383, 127, 127, 255, 383, 127, 127, 127, 255, 383, 383, 255, 255, 255, 255, 383, 383, 382, 382, 382, 383, 127, 127, 254, 254, 383, 383, 506, 447, 431]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_59.zip asks9_59).drop 28) [0xd24aad4600000000cb2a95add441462d0000d44146000000003d9995d441000000003d9995d0add441464a29000000cfad2dd44146c929490000cead4ad44100d642d53dd4414900ceadcb2a00d642d53d49d4412d00d642d53d000095d642d53dc9494ad44129450000410000d3953ed44199000095d642d44145cc35cd3d3a000000d1ad2a4a0000d24aadd44146000041d7ca3d3ecb2a00cb2a0000d7ca3d953ed24acb2aadd441462d000041d7ca3d3e0000d7ca3d9500003dd7ca3d95ad3ed44146d94a2900d73eca3d00d73eca3d00d73eca3d2acead4a00d642d73eca3dcb2a2d00d642d73eca3dd94a29d44145d84939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447, 186, 187, 187, 191, 191, 63, 191, 63, 191, 190, 191, 126, 63, 191, 250, 122, 122, 123, 123, 399, 415, 399, 399, 399, 399, 399, 415, 159, 143, 206, 143, 202, 203, 79, 203, 79, 15, 15, 15, 31, 15, 15, 15, 31, 207, 95, 207, 159, 79, 79, 203, 75, 79]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_59.zip asks9_59).drop 29) [0xcc35cd3d3a00000000000099ca3d953e002a4900004acf49adb1d445d34139000000000049adb19500003dd64245d34100000000459942d341cc35cd3d3a000049000000003d0000d19a42d099ca3d953e49000000464acf49adb1d445d34139cb2a2d000000000000adc949b14a3d00003ece3d999500000000d5c9494a43953dd64245d341000000003ed6459942d341cc35cd3d3a00000000000000adc949b14a95429900000000000099ca3d95b146ad0000d7c949b100d7c949b1d2964299ca3d00d7ca3dadc949d7c949d099ca3db1954a3ed445d3413929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 191, 191, 447, 191, 191, 191, 255, 255, 255, 191, 191, 191, 191, 447, 447, 447, 399, 415, 399, 399, 143, 399, 415, 399, 399, 415, 143, 143, 143, 159, 415, 399, 254, 254, 254, 190, 190, 190, 190, 190, 254, 254, 254, 398, 398, 399, 399, 398, 399, 206, 206, 206, 207, 399, 250, 251, 250, 186, 186, 186, 187, 251, 250, 458, 458]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_59.zip asks9_59).drop 30) [0xca2a2dc92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [510, 507, 255]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_59.zip asks9_59).drop 31) [0xce35cf3d3a00000000d5a1d245ad4a000000d5a1adcc2a4a00cc2a00d24acc2ad1a1ad452d00000000d8a241d7a1aed3ad4a00cd2eca2d0000d6a241d1a1d24aad45290000000000dc99db953ecb3dae41a100d4aed0ad45000000000000da9adc99953ecb3daea2410000000000d9994295cb3d3eae0000dc9900dc99db953ecb3dae41a100000000dd4295cb3d3ea100de3ecb3d41d4aed0ad452dc929494639] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [319, 447, 319, 447, 127, 447, 447, 383, 191, 447, 191, 447, 383, 191, 191, 447, 383, 255, 255, 379, 447, 443, 383, 251, 251, 255, 255, 379, 127, 127, 383, 127, 254, 382, 255, 127, 127, 251, 506, 506, 383, 463, 463]) (by decide +kernel))

theorem certified9_59 : Tree.Certified (pack9_59.zip asks9_59) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

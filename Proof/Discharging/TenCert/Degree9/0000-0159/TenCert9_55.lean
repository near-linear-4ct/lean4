import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_1
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_55.zip asks9_55).drop 0) [0xc92e290000ca9542cb412d3e3900cc29cd2d3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [499, 375, 319, 499, 499, 439, 487]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_55.zip asks9_55).drop 1) [0x4500000000d1ad00ca2ad1ad2da146000000da3a3e00cead00da3ad0953ea146294a0000cd4aad000000cc353a00ca2ad5ad953e2d000000d9a2953e00cdad00da3a00da3ad9a2cdad953e4a29d7a14542d641d349000000000000d1ada1464a423e0000d83e4245d641000000000000d1ada1464a423e0000d83e4245d641cb2ec935310000000000d1ad4a42a146000000ca2a4a4600cf95000000cf95adca2a4a00ca2acf9500cf95d1adca2a4aa146423e00d83e0000ca2aadd7a1d83e4245d6412d0000d43e4a00d83e4500000000d095ceada1464a000000d1adcf9546a1d44a3e0000d9a2cdad4ad7a1d83e4542d64129d34939d23d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [311, 55, 119, 119, 55, 311, 55, 63, 63, 311, 311, 63, 55, 55, 311, 118, 118, 55, 55, 55, 119, 55, 63, 127, 55, 63, 63, 63, 63, 305, 307, 113, 179, 119, 115, 55, 55, 305, 307, 113, 179, 119, 115, 55, 55, 295, 263, 295, 167, 39, 47, 39, 23, 15, 39, 163, 35, 263, 295, 167, 47, 39, 39, 35, 167, 47, 39, 295, 295]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_55.zip asks9_55).drop 2) [0xd6953e000000cc3531954142390000d13acd39423d00000000d8a1953e000000cb31359541420000000000dca245dba196d6953e00cb310000d9a245d4a1d63e9541423900000000000000e1aeb1e7ad4ae5499645a100d596d29541d13acd39423dce2a2d00000000d0353a0000daa245d8a1953e0000d03a3500d73e00d4a1d73e00d4a1d73ecf2eca2d313595414200000000d89545a100cc35000000ddad4ac949b1000000dfaeddadb14ac949dca245dba196d6953e00000000e2b14ac949a245000000e846b1c9494ad345a1e33e000000ddad4ac949b1000000dfaee4adb14ac949d9a245d4a1d63e9541423900000000000000dfaeddadb14ac94996a2450000000000ddad46b1c9494a96000000cf2eca2dad0000cf2eca2ddeb2ade0b14ac9499645a100000000e846b1c9494aa100e64ac94945d596d29541d13acd39423d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [103, 111, 103, 111, 295, 227, 231, 227, 231, 359, 167, 175, 167, 175, 303, 167, 167, 175, 303, 423, 423, 311, 183, 183, 191, 191, 191, 183, 63, 55, 63, 55, 63, 311, 311, 55, 55, 63, 63, 63, 55, 375, 311, 311, 311, 311, 419, 423, 455, 327, 343, 423, 423, 343, 271, 295, 319, 358, 230, 231, 230, 359, 422, 422, 311, 438, 438, 374, 310, 310, 374, 310, 311, 486, 486, 358, 422, 358, 295, 319, 482, 311, 498, 498, 370, 370, 307, 311, 482]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_55.zip asks9_55).drop 3) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_55.zip asks9_55).drop 4) [0xd03a354a2900c92949000000cc354a2900c9294900000000d22aad314a000000cb314aadce2a2d00cc35d34a29d5493e390000d13a2d00000000cf2eca2d3531d13a4a29d449cd393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [419, 423, 423, 183, 167, 179, 247, 247, 246, 246, 243, 242, 243, 243, 183, 439, 191, 183, 167, 423, 423, 175, 167]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_55.zip asks9_55).drop 5) [0xcd2a2d0000ce3a35290000cd2a2d00000000b10049a1410000b100490000b1004945a5290000cb35310000000049000000454a0000d2a64549b1a141000000ca31009542a10000000000ca31a2b149460045d1a141a5cd2a2d0000b100490000490000d2a645000000d2a6454ab1c949a141000000b100494500000000450000cb3546d345b1c9494ad09542a10000000000cb35a2464ab1c9490000b1004945d1a141a5293e390000cf3acd2a2d00000000b10049a1410000b100490000b1004945a5cf3a29cc393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [167, 167, 175, 167, 167, 175, 167, 167, 175, 303, 303, 422, 434, 119, 119, 127, 119, 119, 127, 127, 119, 119, 119, 119, 119, 119, 375, 119, 119, 127, 375, 119, 119, 247, 127, 127, 127, 119, 119, 119, 127, 374, 374, 374, 119, 118, 374, 374, 374, 375, 374, 118, 118, 246, 119, 247, 246, 246, 374, 374, 498, 498, 183, 183, 191, 183, 183, 191, 183, 183, 191, 319, 319, 438, 435, 423, 423, 422, 419]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_55.zip asks9_55).drop 6) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_55.zip asks9_55).drop 7) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_55.zip asks9_55).drop 8) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_55.zip asks9_55).drop 9) [0xd74aad4600cf2a00cf2a0000d74acf2a95add941462d0000000000003d99ad95d94146000000003d9995d94100d02eca2d000000003d9995d941d02eca2d35310000db3d00003edb3d9995d6add941464a290000cb312d00d5ad000000003d9995d5ad2dd94146c92949000000d12e31d4ad4ad94100ce2a00dc42da3d00dc42da3d3531d9414900dc42da3dd4adcf2a000095dc42da3d49d9412d00dc42da3d000000e0993e95dc42da3dc9494ad94129450000410000d8953ed94199000095dc42d94145d33dd2353a000000d12ecc354a310000cc35310000cc3531d74aadd94146000041ddcd3d3ecb31cf2a0000ddcd3d953ecf2a0000003dddcd3d953ed74acf2aadd941462d000041ddcd3d3ecc3500009900003dddcd3d95ddcd3dddcd3d95ad3ed94146df4a290000d12ecc35310000dd3ecd3d2a00dd3ecd3dd12ecc3531d4ad4a00dc42dd3ecd3dcf2a2d00dc42dd3ecd3ddf4a29d94145de4939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 191, 177, 177, 240, 240, 240, 55, 55, 183, 191, 55, 183, 182, 182, 182, 54, 55, 55, 183, 242, 241, 114, 113, 113, 114, 113, 391, 407, 391, 391, 391, 391, 391, 399, 391, 135, 135, 143, 135, 131, 135, 193, 192, 193, 194, 7, 7, 7, 15, 67, 71, 67, 7, 15, 15, 7, 3, 3, 3, 7, 67, 7, 7, 7, 23, 135, 135, 135, 71, 143, 71, 198, 135, 71, 71, 194, 66, 67]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_55.zip asks9_55).drop 10) [0x3d99b19500003ddf4245db41353100d33dd2353a000049000000cc35d12e31ce2a49000000464ad549adb1dc45db41390000000000003d994900004ad549adb195000000ddad953ddf4245db4100000000459942db41d33dd2353a00000000000099cd3d953e46ad0000000099cd3d953e49000000000099cd3d953e4a000099000000da964299cd3d0000d99a42cb31d799cd3d953e49000000000099cd3d953e460000000099cd3d953ed8464ad549adb1dc45db4139cf2a2d00003d0000000049000000d02eca2d3531d6adc949b14a3d000000423ed43d99950000950000dec9494a00ddaddec9494a43953ddf4245db41000000003edf459942db41d33dd2353a00000000adc949b14a0000000000adc949b14a0000004900cc35d6adc949b14a95429900000099cd3d950000000099cd3d9500003d00cc35d799cd3d95b146ad00e0c949b1000049e0c949b1000049e0c949b1da964299cd3de0cd3de0cd3dadc949e0c949d799cd3db1954a3edc45db413929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 247, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 191, 439, 183, 183, 183, 191, 391, 407, 391, 391, 143, 135, 391, 391, 399, 391, 391, 391, 131, 135, 135, 135, 135, 135, 391, 391, 391, 182, 182, 182, 183, 182, 182, 182, 183, 247, 182, 182, 182, 182, 183, 182, 183, 182, 182, 182, 183, 246, 182, 182, 182, 183, 182, 182, 182, 183, 246, 247, 390, 390, 391, 391, 134, 391, 390, 198, 199, 134, 134, 134, 199, 198, 390, 242, 242, 242, 240, 240, 242, 242, 242, 450, 386, 387, 386, 386, 386, 195, 387, 450, 450]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_55.zip asks9_55).drop 11) [0xcc353a00ca313945cb2a2dc92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [502, 471, 455, 246, 498, 247]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_55.zip asks9_55).drop 12) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_55.zip asks9_55).drop 13) [0xcf2a4a0000d6a1cf2aad452d0000d8ad4a0000d6a1d74aad452900000000000000e29a95e4993ee63dae41a100d9aed5ad452dc929494600d33dd2353a0000490000d12ecc3531000000cf2a41a1000000dca241daa1adcf2a4a0000d441a1cf2a0000dba241d74acf2ad6a1ad452d000000daad41a100cc35000000df993ecd3d95000000e09ae499953ecd3ddea241dda1aed8ad4a00d02eca2dcc35000000df993ecd3d95000000e09ae499953ecd3ddba241d6a1d74aad4529000000000000e09ae499953ecd3daea241000000cc3531ae0000e49900e499e1953ecd3dae41a100ce2a00d9aed5adcc35314500000000df993ecd3d95ae00000000e09ae499953ecd3dae000000e49900cb31e09ae499953ecd3daea24100000000e399420000cb31df994295cd3d3eae0000e499e1953ecd3d00cb31e49900cb31e499e1953ecd3dae41a1000000df993ecd3d950000e54200e54295cd3d3ea100d4a1e73ecd3d41d9aed5ad452dc929494639] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [311, 311, 319, 311, 63, 63, 55, 439, 439, 319, 311, 183, 183, 191, 191, 183, 119, 183, 191, 183, 119, 183, 183, 191, 127, 191, 191, 183, 127, 371, 497, 435, 435, 371, 243, 243, 119, 179, 179, 183, 119, 243, 243, 183, 183, 191, 191, 191, 183, 371, 55, 55, 63, 63, 63, 55, 375, 119, 119, 119, 246, 246, 118, 118, 247, 247, 118, 118, 119, 119, 497, 497, 119, 119, 455, 327, 391, 399, 391, 335, 199, 199, 451, 199, 327, 327, 79, 199, 327, 199, 79, 451, 335]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_55.zip asks9_55).drop 14) [0xca2a2d0000cb353a00c9353929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 463, 502, 499]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_55.zip asks9_55).drop 15) [0xa5ad4a0000cd353a000000a5ad39cc2a2d0000cd353a0000000095003da54500000095003d000095003d413ea139000000000000d1a2413d95a5450000a50000a545a100ce3dcd353a000095003d00003d0000d1a241000000d1a2413e95cb3da54500000095003d4100000000410000ca3542d24195cb3d3ecfad46a50000000000ca35a6423e95cb3d000095003d41d0a545a1394a290000cd353a0000ca3531390000cd353a000000000000d3a2413e95cb3da545000000000000a5454295cb3d0000d2a595cb3d413ea1392dc92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [55, 183, 55, 55, 55, 183, 183, 183, 63, 63, 191, 183, 119, 119, 215, 199, 243, 243, 215, 199, 311, 311, 319, 311, 311, 319, 319, 311, 311, 311, 311, 311, 311, 375, 311, 311, 319, 375, 311, 311, 439, 319, 319, 319, 311, 311, 311, 319, 455, 327, 327, 327, 335, 271, 271, 391, 391, 335, 335, 183, 183, 191, 183, 183, 191, 191, 183, 183, 191, 127, 127, 247, 207, 119, 119, 246, 247, 207, 115, 115, 242, 243]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_55.zip asks9_55).drop 16) [0xcb353a000095003d000095000095003d41a139ca2a2d0000cb353a00000000000000b10045a241a53e95c93d00003d00003d95000000cca53e95c93d41a13929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [311, 447, 439, 311, 311, 439, 439, 311, 311, 183, 439, 319, 319, 447, 439, 471, 455, 438, 438, 439, 374, 438, 438, 438, 439, 471, 455, 498]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_55.zip asks9_55).drop 17) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_55.zip asks9_55).drop 18) [0xca2a452d00cf4a29ce4939000000cd4500cd45492d0000ccad46cd452941cb3ac9393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [327, 327, 199, 199, 451, 391, 183, 183, 183, 435, 423]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_55.zip asks9_55).drop 19) [0xcb3ac939ca2a2d00cb3ac939293d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [455, 455, 498, 439]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_55.zip asks9_55).drop 20) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_55.zip asks9_55).drop 21) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_55.zip asks9_55).drop 22) [0xca2a4500000000cb353acc394145492d0000cb3ac9393529] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [463, 503, 503, 463, 247, 247, 247, 247, 499]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_55.zip asks9_55).drop 23) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_55.zip asks9_55).drop 24) [0xc9] = true :=
  by decide +kernel

private theorem part25 : Tree.checks ((pack9_55.zip asks9_55).drop 25) [0xd2893a000000000046d749b1d6453e420000000046d749b1d64542d2893a3135000000b1d645add74900d64500000046d749b1cf89d6453e42000000b1d645add749db31353900d142000000ce2eadd749d1423100d142d0890000000045b1ce2eadd749d142d089313a35000000004ab1d645add749d142000000b1d645add142d749db3135393d00d9d64546d7490000d9d64546d7493ecb3d00d9d64546d7490000da4ab1d9d64546d749cb3d3e3900ce2ed7490000d9d645ad46ce2ed749d2893a0000b1d9d64546d749d53acb3d3edb39353141000000d3893e42cc2add3900cc2aca310000cc2ad64542d289ca313add3935df3d000049d946d645dd390000b1d749d946d645dd393ecb3dcc2a00000049d946d645d2893a00d749d946d645d53a3ecb3ddd39cc2aca3135412d000000d43e3a8900d64500d389d6453e42000000d389d6453e42000045d84ad749cd2ec92d0000d8d749b14ad64500000049d8d749b14ad389d6453e42310000dc3ed64542d289000045d84ad749cd2ec92d00000049d8d749b14adc3ed64542d289313a35de3900d946d84ad645d74900d84ad645d74900d946d84ad645d7493100d946d84ad645d749d28900d946d84ad645d749d289313a3500d946d84ad645d74900d946d84ad645d74900d946d84ad645d74931d53a353ede3941e03d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [207, 247, 247, 223, 223, 223, 199, 223, 15, 15, 15, 11, 15, 263, 263, 15, 15, 15, 15, 31, 75, 79, 263, 327, 327, 263, 279, 279, 327, 279, 198, 198, 199, 454, 214, 215, 214, 215, 262, 263, 326, 326, 342, 342, 202, 203, 200, 201, 456, 243, 242, 210, 210, 466, 240, 112, 115, 113, 82, 83, 83, 82, 72, 72, 72, 74, 322, 328, 75, 450, 338, 112, 115, 113, 18, 23, 19, 274, 82, 87, 83, 10, 15, 11, 266, 74, 79, 75, 330, 330, 322, 323, 338]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_55.zip asks9_55).drop 26) [0xcb2a2d0000cd893ad039293e4100d12dd2293d00000000ce3acf393e410000ca413acf393d3500d0390000d0393e0000ce3a3ed0393541d23dcc2e29c92d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [203, 219, 215, 215, 91, 218, 203, 203, 218, 122, 242, 243, 231, 215, 246, 243, 215, 119]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_55.zip asks9_55).drop 27) [0xcb3a3ecc393541cd3dca2e29c92d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [463, 479, 499, 379, 506, 503]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_55.zip asks9_55).drop 28) [0x450000ceadaed24549894600cda1db3e410000db3e41000000d9ad4ad24500daceadaed2454946000000d7ad4ad24500d4a2c929d2454946cda1db3e413100d089000000d7ad4a46d245d849cda1db3e41000000d9ad4ad245d84946d0890000d4a200ca2dd629d7ad4a46d245d849cda1db3e41313a35000000d9ad4ad245d5490000cfad4ac949d245cc2e290000d9ad4ad245d5492d460000d4a246d245d5490000d64ac94946d24529000000d7ad4ad54946d2452dcda1db3e410000000000dc42a12d0000d142a1cfad294ad245d5494600000000cb2a2dd629d7ad4a46d245d549cda1db3e41dd313539d33d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [23, 275, 23, 55, 279, 279, 23, 23, 337, 87, 343, 279, 87, 343, 23, 279, 151, 95, 343, 343, 339, 87, 339, 87, 343, 282, 95, 31, 271, 31, 287, 279, 87, 343, 391, 159, 271, 31, 287, 351, 335, 95, 351, 455, 455, 407, 343, 351, 343, 343, 407, 351]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_55.zip asks9_55).drop 29) [0xce893a350000d731353900000000c92dd5294231000000c92dd529cfa13142cc893a350000cb89d5422900d3422d00cb8900d32dd52942d73135393d00000000d629c92d3e3100d13e0000ca2e29c92dcda1d13e313a350000cda129002d00d629d42d3e00cda1d03ed7313539d23d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [279, 338, 343, 279, 339, 283, 283, 343, 331, 335, 343, 343, 370, 311, 343, 279, 338, 267, 327, 271, 331, 335, 343, 343, 343, 343, 287, 351, 351]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_55.zip asks9_55).drop 30) [0xca3135393d000000ca313539c93d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 351, 351, 503, 351, 351, 383]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_55.zip asks9_55).drop 31) [0xc93d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 383]) (by decide +kernel))

theorem certified9_55 : Tree.Certified (pack9_55.zip asks9_55) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

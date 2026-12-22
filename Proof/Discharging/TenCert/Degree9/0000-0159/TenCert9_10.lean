import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_0
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_10.zip asks9_10).drop 0) [0xca390000cc31360000cc3136cd3e950000d032cc3136000000c9a1293100c9a12dcd3e0000cf3acd3e7dd032cc31369541ca39ce3542cb3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [463, 455, 399, 399, 462, 455, 335, 335, 271, 303, 271, 303, 319]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_10.zip asks9_10).drop 1) [0xcc3e950000cb313600cc3e0000cc3e7dce32cb31369541c939cd3542ca3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [463, 463, 463, 335, 367, 271, 271, 319]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_10.zip asks9_10).drop 2) [0xcb2e00cc2acb2ead4a310000d13e95ca2a2d000000d13e9531c92dd54a29d0490000d54a29d0490000ca2ad33a2d00d33ad54a29d0497dd432cf3136d235cd39ce3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [143, 143, 169, 143, 135, 143, 143, 167, 143, 143, 173, 172, 174, 163]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_10.zip asks9_10).drop 3) [0xb1000000d0a645002ab149a14100cd2e0000000000a14146002ab10000cea1002ab14549a50000d53e4100d53ea19531000000a195cc2e000000000000d1a6454ab1c949a141000000000000a141464ab1c949000000cfa14ab1c94945a5000000b100490045d53e41000000d77d3a41d53ea1953129000000000000d0a64549b1a141000000a10000a14142a5cb2aca290000cb2aca29d53e410000cb2aca2941d53ea1952d0000cb2a2d000000a1952900d73a000000a195d73acb2a2d00000000b10049a1410000b100490000b1004945a50000d53e4100d53ea195d73a297dd832d43136d635d239d33d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [271, 271, 303, 143, 143, 143, 143, 143, 143, 143, 143, 143, 271, 271, 270, 270, 398, 394, 263, 263, 391, 390, 387, 270, 271, 270, 303, 270, 270, 270, 271, 303, 15, 15, 142, 142, 271, 271, 271, 271, 271, 271, 15, 15, 47, 303, 15, 175, 143, 15, 15, 15, 143, 175, 143, 47, 47, 175, 143, 271, 271, 291, 291, 387, 270, 270, 303, 142, 270, 143, 142, 270, 270, 270, 142, 143, 396, 142, 15, 15, 143, 142, 143, 271, 271, 418]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_10.zip asks9_10).drop 4) [0xcb3136cc35c939ca3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [175, 431]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_10.zip asks9_10).drop 5) [0xcb3136cc35c939ca3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 431]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_10.zip asks9_10).drop 6) [0xcd32cb3136cc35c939ca3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 431]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_10.zip asks9_10).drop 7) [0xcd32cb3136cc35c939ca3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 431]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_10.zip asks9_10).drop 8) [0xc939ca3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_10.zip asks9_10).drop 9) [0xc939ca3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_10.zip asks9_10).drop 10) [0xcb3136cc35c939ca3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 431]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_10.zip asks9_10).drop 11) [0xcb3136cc35c939ca3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 431]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_10.zip asks9_10).drop 12) [0xc93d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_10.zip asks9_10).drop 13) [0xc93d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_10.zip asks9_10).drop 14) [0xc9] = true :=
  by decide +kernel

private theorem part15 : Tree.checks ((pack9_10.zip asks9_10).drop 15) [0x41ad46d3450000ddb146d345cb2a49000000ce2e4ab1000000ce2eb195d4410000ce2e95dfb1d441ad460000d69941ddb10000dead95d441ddb14649d345310000000000003d9946ad95000000003d9995490000000049ad9900000049ad3d000000003d994add49000000003d994adf46dd49ad95b1000049d446000049d446d5953dd69941d345cc2a2d00003d0000ad0000d8b2adc949d7c949b14a950000d5953dd69941cd2e0000000049d7c949b14a9900000049d7c949b14a3d0000003d99000000003d99dfb146ad0000003d990000003d9900d53d000042d53d9946d8b2adc949d7c949b14a950000d446d7b14ac949000000b14ac949d446d5953dd6994131ca2dd34529000000000041ad46d34599da7d0000003ed64199d345da7dcb2a490000000000addd4995b1d3454200d44600d44649d3454100000000ce2ead00ddb1493e95000000addd49b10000d096b1cf953ed34542d64199da7d3100000000000049ad95b1d34542000049d446d34541000000004900000049add345b13e950000000049adb10000d096b1cf953ed34542d64199da7dcc2a2d0000000049d7c949b14a95d34500cd2e0000d446d7b14ac94931ca2dd34541000000d7c949b14ad34531ca2d0000cd2e00000049d7c949b14ad34531ca2d3e9500000049d7c949b14a0000d7c949b14ad096cf953ed34542d64199da7d29db3d3a000000000041ad46d345990000003ed64199d345cb2a490000d59546d3450000d59546cb2ad34549db3a3d0000d3454200d34541000095000000953ed34542d641990000d69941d595d345db3a3dcc2a2d000000d7c949b14a95d3450000d7b14ac949d3454100000000d7c949b14ad3453e950000d7c949b14a00d096cf953ed34542d641990000d7c949b14a000049d446d69941d595d345db3a3d2900000000b1d441ad46d34500ddb100d441ddb146d345cb2a490000000000003d9946ad95000000003d9995490000000049ad9900000049ad3d000000003d994add49000000003d994adf46dd49ad95b1000049d446000049d446d5953dd69941d345cc2a2d0000000049d7c949b14a9900000049d7c949b14a3d0000003d99000000003d99dfb146ad0000003d990000003d9900d53d000042d53d9946d8b2adc949d7c949b14a950000d446d7b14ac949000000b14ac949d446d5953dd69941d34529da3a7ddc32d23136d935d139] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [143, 175, 175, 175, 143, 143, 175, 175, 143, 143, 143, 143, 143, 143, 143, 143, 143, 207, 143, 143, 143, 143, 143, 143, 143, 143, 143, 399, 142, 143, 142, 143, 142, 142, 142, 207, 142, 142, 142, 206, 142, 142, 142, 142, 142, 142, 399, 142, 142, 142, 143, 142, 142, 142, 206, 207, 143, 201, 201, 200, 201, 200, 200, 135, 135, 135, 143, 391, 135, 143, 135, 143, 399, 391, 135, 143, 135, 143, 399, 390, 390, 390, 390, 390, 390, 391, 390, 390, 391, 385, 192, 385, 193, 384, 387, 385, 129, 192, 193, 193, 384, 143, 175, 143, 143, 143, 143, 143, 143, 387, 399, 143, 175, 391, 175, 143, 387, 143, 143, 143, 399, 398, 143, 142, 142, 142, 143, 142, 142, 142, 142, 142, 399, 398, 142, 143, 142, 142, 142, 399, 143, 398, 398, 143, 142, 175, 143, 142, 396, 143, 399, 398, 142, 143, 142, 175, 399, 143, 398, 384, 387, 385, 129, 192, 193, 193, 384, 143, 175, 175, 175, 143, 143, 175, 175, 143, 143, 143, 143, 143, 143, 143, 143, 143, 207, 143, 143, 143, 143, 143, 143, 143, 143, 143, 399, 387, 387, 195, 199, 195, 199, 387, 387, 142, 143, 142, 143, 142, 142, 142, 207, 142, 142, 142, 206, 142, 142, 142, 142, 142, 142, 399, 142, 142, 142, 143, 142, 142, 142, 206, 207, 143, 206, 143, 142, 206, 204, 143, 204, 207, 143, 204, 207, 206, 192, 192, 192, 192, 193, 193]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_10.zip asks9_10).drop 16) [0xd2ad4549310000c949450000c9494531290000ca2a002900d2adca2ac92945492d00000000cd419900000000959942cf7d4549310000c949450000cf7d9900cf7dc949453129000000ca2a0029990000004100cd4100cd419599424549cf7d2dd03d3a0000000000d03a3d45ca2a2dc9294900000000d2ad45ca2a2dc92949cf3a7dd132cc3136ce35cb39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [206, 206, 458, 207, 454, 454, 198, 450, 199, 399, 399, 399, 399, 399, 207, 206, 175, 207, 207, 207, 175, 231, 231, 398, 398, 398, 399, 238, 175, 238, 482, 206, 207, 206, 207, 207, 207, 207, 207, 206, 206, 207, 451]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_10.zip asks9_10).drop 17) [0xcc7d293100cc7d2dcd3d3a0000cc3a7dce32ca3136cb35c939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [463, 455, 463, 463, 494, 487, 463]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_10.zip asks9_10).drop 18) [0xd932cfa1ad4ad34536460000da4a46d345cc2e0000da4a46d345cc2ed932362900000000cfad41a100cb2ac9290000d1a241cb2acfa1c929ad4a46d345ce322d00000000cfa1ad4ad345460000da4ad34546cc2e29000000cb2ac92900cb2acfa1c929ad4ad34546ce322dd77dd83d3ad23900000000cfad41a100000000cd2e41a1ca2d2ada290000d1a241d02acfa1da29ad4a46d34500000000cfad41a100000000cd2e41a1ca2d2ada290000db9941d02acfa1da29ad4ad34546d77dd83d3ad239d43631d635d549] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [143, 207, 332, 78, 78, 78, 79, 79, 79, 79, 207, 207, 332, 78, 78, 78, 79, 79, 79, 79, 199, 71, 71, 79, 67, 71, 193, 321, 67, 79, 207, 207, 78, 79, 79, 79, 79, 75, 79, 71, 79, 201, 328, 73, 449, 79]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_10.zip asks9_10).drop 19) [0xd37d3ad0390000d37dd43d3ad039d136310000d532cd2e3600cd2ed43dd37d3ad03900000000d645a1ad460000450000cfad46d7454ab1c94900000000d645a1ad460000450000cfad46d7454ab1c949d37dd43d3ad039d136312900cc2aca2900cc2aca29d37dd43d3a0000d43a3d00cc2aca29d33a7dce32cb3136d0392dd235] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [462, 455, 455, 462, 462, 207, 239, 207, 207, 207, 207, 239, 239, 207, 239, 207, 207, 207, 207, 239, 239, 451, 459, 455, 462, 462, 450, 458]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_10.zip asks9_10).drop 20) [0xcc36310000ce7d3acb3900cb39cc3631290000ca32c93136cb392dcd35] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 495, 463, 495, 494, 506]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_10.zip asks9_10).drop 21) [0xca3900cb3631290000c93136ca392dcc35] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 495, 495, 510]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_10.zip asks9_10).drop 22) [0xd47d3ad0390000d47dd53d3ad039d136310000d632cb2e3600cb2ed53dd47d3ad0390000d8a5450000a50000a545a10000950000000041953ea1d47dd53d3ad039d13631290000d8a5450000a50000a545a10000950000000041953ea1d47dd53d3a0000d53a3d0000d8a5450000a50000a545a1d43a7dcd32c93136d0392dd3350000d47d3ad03900cd3200cd32d47dd53d3ad0392d0000d47dd53d3ad039d13631d335000000d53d3ad0392d00d039d13631d335ce4500d0390000d47dd53d3ad0392d0000d53d3ad039d13631d335d845a5ad00cfad00d53dd47d3ad039d3350000d47dd53d3ad039d136d335cc2ecfad31ca2d2ad7294ad249] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [204, 204, 193, 200, 111, 111, 79, 79, 105, 111, 111, 111, 121, 206, 206, 199, 206, 193, 201, 79, 79, 79, 111, 111, 111, 199, 199, 175, 143, 143, 175, 143, 175, 79, 79, 79, 111, 111, 111, 175, 143, 143, 175, 143, 175, 79, 79, 79, 111, 111, 111, 195, 203, 199, 206, 206, 193, 201]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_10.zip asks9_10).drop 23) [0xd7323600d63dd57d3ad1390000003d000000a13d410000d33d419599000095000000000041953e99a1d57dd63d3ad139d236310000003d000000a13d410000d33d419599000095000000000041953e99a1d57dd63d3a0000d63a3d0000003d000000a13d410000d33d419599d53a7dce32cb3136d139cc2a2d00cd2e0000d3953d0000d3953da1000000004500b1a53d0000000000b1000000cfb14ac949ad4596423d0000d0963d41a10000b1004900d33d0000a1d33d41a5959931ca2d0000000000004199a53e950000000041000041953e99a1d57dd63d3a000095000000000041953e99a100000041a1d395d63a3d00cd2eca2d000000004500b1a53d00004100000000b1000000cfb14ac949ad45964200d096413da10000b1004900d33d0000a1d33d41a59599d53a7dd732d23136d13929d435] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [399, 399, 271, 79, 79, 111, 399, 143, 175, 271, 271, 143, 399, 303, 399, 399, 271, 47, 143, 303, 399, 331, 391, 391, 391, 399, 271, 391, 399, 271, 391, 399, 399, 271, 399, 399, 399, 271, 399, 303, 303, 303, 431, 399, 399, 399, 271, 79, 79, 111, 399, 399, 143, 175, 271, 271, 143, 399, 303, 399, 271, 47, 143, 303, 399, 271, 271, 303, 303, 451, 398, 334, 398, 398, 398, 398, 399, 334, 454, 454, 399, 271, 398, 399, 271, 398, 399, 398, 334, 398, 398, 398, 398, 399, 334, 399, 271, 398, 399, 271, 398, 399, 398, 334, 398, 398, 398, 398, 399, 334, 450, 458, 451]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_10.zip asks9_10).drop 24) [0xca3900cb3631290000c93136ca392dcc35] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [239, 495, 239, 239, 254]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_10.zip asks9_10).drop 25) [0xca3900cb3631290000c93136ca392dcc35] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 495, 495, 510]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_10.zip asks9_10).drop 26) [0xcf36310000d23d3ace3900ce39cf3631290000cc32c93136ce392dd135000000d23d3ace392d00ce39cf3631d13500ce39d13500cf36d135cdadcb2e31ca2d2ad3294ad049] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [236, 233, 239, 239, 239, 249, 239, 239, 239, 239, 239, 238, 249]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_10.zip asks9_10).drop 27) [0xcd3900cd39ce3631cf350000cc32ca3136cd39cf35cb2a2d0000ce3136cd39cf3500000000d03d3ace3136cd39cf354ab1c94929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [239, 239, 239, 255, 239, 239, 494, 494, 494, 490]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_10.zip asks9_10).drop 28) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_10.zip asks9_10).drop 29) [0xcd3900ce3631290000c93136cd392dd0350000cd392d00ce3631d03500d03500ccadcb2e31ca2d2ad1294acf49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [252, 249, 239, 239, 251, 239, 239, 239, 239, 254]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_10.zip asks9_10).drop 30) [0xcd3900cd39ce3631cf350000cc32ca3136cd39cf35cb2a2d0000ce3136cd39cf3500000000d03d3ace3136cd39cf354ab1c94929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [239, 239, 239, 255, 239, 239, 494, 494, 494, 490]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_10.zip asks9_10).drop 31) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

theorem certified9_10 : Tree.Certified (pack9_10.zip asks9_10) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

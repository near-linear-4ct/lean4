import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_1
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_60.zip asks9_60).drop 0) [0xcb2a2d000000cc35cd3d3a000000000000cfa2413e95ca3da5450000000000004195ca3d3e00ad46a5000095003d0041cea545a1394a29000000cd3d3a0000000095003da54500000095003d000095003d413ea1392dc92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 191, 447, 191, 191, 447, 447, 191, 191, 447, 383, 383, 239, 223, 251, 383, 319, 319, 447, 383, 319, 319, 319, 447, 383, 383, 447, 447, 447, 447, 383, 383, 463, 463, 255, 255, 251]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_60.zip asks9_60).drop 1) [0xc92a2d0000ca3d3a000095003d000095000095003d41a13929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447, 447, 383, 447, 447, 447, 447, 495, 479, 510, 507]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_60.zip asks9_60).drop 2) [0xca3ac9393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [463, 447]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_60.zip asks9_60).drop 3) [0xca2a2d00cb3ac939293d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 510, 507, 447]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_60.zip asks9_60).drop 4) [0xc9] = true :=
  by decide +kernel

private theorem part5 : Tree.checks ((pack9_60.zip asks9_60).drop 5) [0xd13e893a00000000b1d345add4493500d34500000046d449b1cb89d3453e42390000cd42cc893a000000b1d345add449000000004ab1d345add44935cd42393d0000b1d6d34546d44941000000d3454200d345d13e893aca2ad839da3d0000000049d646d34535000049d646d345cf35893ad83900d449d646d34500d449d646d345d235ce893ad8393ec93dca2a412d00000000d0894ad3453e4200000000d7353e4ad345420000cf354ad345d13e893ad93900d54ad345d44900d54ad345d44900d646d54ad345d4493500d646d54ad345d449cf35893ad93900d646d54ad34500d646d54ad345d235ce893ad939d4493e41db3d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 255, 207, 207, 287, 95, 271, 271, 31, 271, 271, 95, 335, 335, 206, 206, 222, 223, 206, 207, 462, 462, 286, 270, 271, 334, 250, 251, 122, 123, 123, 122, 90, 95, 91, 330, 458, 58, 63, 59, 282, 90, 95, 91, 346, 346, 330, 331]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_60.zip asks9_60).drop 6) [0xc92e290000ca893acb392d3e4100cd29cc2d3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [251, 239, 223, 251, 251, 223, 127]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_60.zip asks9_60).drop 7) [0xd4ad4acd45d349893a4600000000ca2a2d0000cc42a129d4ad4acd45d049463900000000d2ad4a46cd450000cfa2c929cd4546493acba1000000cfa2d129d2ad4a46cd45d049cba139d53e41ce3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [63, 31, 63, 223, 351, 287, 95, 351, 415, 287, 287, 95, 347, 95, 351, 351, 351, 399, 463, 351]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_60.zip asks9_60).drop 8) [0xca893a4200c98900ce2dd02942393d000000cc893a3e00cba100cf2dd1293e39cd3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [378, 287, 335, 351, 351, 378, 319, 335, 351, 351, 351]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_60.zip asks9_60).drop 9) [0xca2a2d00000000cd3a893e0000cb89d2413e390000cc893ad139ce413d4a290000cf39d03d2dc92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 251, 463, 479, 415, 415, 479, 415, 479, 255, 255, 251]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_60.zip asks9_60).drop 10) [0xcb89413e39000000cc893a41000000ad450000a10000ad0000ada14541393d000000cf3a893e0000cb8900ce35cb89413e390000cc893a0000cd35cc893a410000a10000a10000a1ad4500000000d1b149ad4600000000d1b149ad46a100000000d4a2a549b10000d1b149ad000000d3aed0a549b10000a5d6b1ada14541393dca2a2d000000cf3a893e000000b10049000000a50000a5c949b14a4535000000a10000ad4535cb890000a10000ad0000ada145ce35cb89413e390000a10000a10000a1ad450000a10000ad0000ada1450000a10000ad0000ada145cd35cc893a410000b100490000b10049a10000490000000000a5c949ae42b1a10000b10049000000d2b14ac94942a1ad450000000000d7a246a54ab1c94900000000d2ad464ab1c949a100000000d4a2a54ab1c9490000d24ab1c949ad000000d5ae4ac949d0a5b1000000a5d2b14ac949ada14541393d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 127, 127, 127, 255, 127, 255, 127, 127, 127, 255, 255, 127, 127, 255, 127, 127, 127, 127, 255, 127, 127, 127, 383, 127, 127, 127, 127, 127, 383, 383, 383, 127, 127, 127, 127, 127, 127, 127, 127, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 351, 351, 351, 351, 351, 351, 287, 287, 287, 287, 287, 287, 287, 287, 287, 319, 415, 159, 159, 159, 159, 191, 159, 159, 191, 415, 463, 399, 415, 126, 126, 382, 126, 127, 127, 126, 382, 127, 127, 127, 127, 126, 382, 382, 127, 126, 382, 382, 382, 382, 382, 382, 382, 382, 462, 462, 462, 463, 414, 414, 414, 463, 399, 415, 378, 378, 378, 378, 378, 378, 378, 378, 378, 490, 459, 474, 442, 474, 411, 474]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_60.zip asks9_60).drop 11) [0xcc2aad4a3ecd410000ce42cbad4acd4145000000d03900d0393dadca2a3ecd4100ce42cbadca2acd41452d0000d03900d0393d3ecd410000ce42d039cf3d3ecd4145000000d3893ad039d23d3e00d0390000d3893ace42d0393ecf3d45cd414a290000003dd0390000d3893ad039d13d2d3ecd410000ce42d0393ecf3d000000d3893ace42d0393ecf3d2dcd4145c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [159, 415, 159, 155, 159, 191, 191, 187, 187, 191, 399, 415, 415, 175, 159, 191, 159, 191, 191, 191, 191, 126, 191, 191, 127, 191, 122, 250, 251, 123, 251, 191]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_60.zip asks9_60).drop 12) [0xd0893a0000cb898ad94539ce3d3e9542000000add54546d649410000003d0000cb898a00cb893d393e0000000000d3358a96393e0000cb89d745393d000000d0893a00d2cb898ad94539ce3d3e9542000000d5459600d54500d1cc9596893a000000dcad46d6498ad545393e00d545d88900dd46d649cd8acb89d545393d41ca2a2d00000000cf3a893d0000d295cb898a00cd8acb893d393e00000000da45893a0000d496cb898ad945393e00d74500cd8acb89d745393d000000da45d0893a00d2cb898ad945393ece3d9542000000ad46db4ad545c9494129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 447, 431, 399, 415, 319, 287, 287, 447, 287, 287, 351, 319, 319, 287, 447, 287, 319, 287, 447, 191, 430, 254, 254, 446, 478, 430, 430, 479, 414, 447, 430, 399, 415, 318, 350, 350, 319, 350, 350, 319, 318, 318, 447, 318, 287, 447, 250, 251, 251, 442, 447, 427, 399, 415, 378, 378]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_60.zip asks9_60).drop 13) [0xd14145000000d3a1464100d1414500000000d0a1423dd54146cc45ad4a00000000d4390000d439423da13e0000d6a23ed3a1410000d43900d4393d3e00003dd242a1d141454649000000000000d0a1423dadca2a4a00000000ce893a95d4390000cd3a89d4393d3ed3a14100003d000000cfa1d439953e00d795d439d2a13d42d1414546000000003d00d4390000cf95d439423da13e0000d43900d4393dd6a23ed3a1410000d4390000cd3a89d4393d3e0000d4393e00d4393dd242a1d1414546492d000000d1453e41000000d2a1454200d896cb95413d00000000d3a146d1453e41000000d79545420000d346a1d145413d000000ce95460000ce954245000000c9494ad3a1d14546ce95413ecd3d893ad43929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [287, 127, 383, 351, 319, 351, 383, 415, 303, 431, 399, 431, 447, 431, 319, 415, 399, 463, 399, 399, 415, 399, 479, 415, 319, 319, 447, 159, 191, 159, 447, 191, 191, 447, 159, 63, 159, 191, 191, 447, 127, 63, 63, 351, 319, 319, 319, 175, 191, 191, 191, 63, 447, 255, 127, 127, 127, 127, 127, 315, 315, 187, 159, 447, 251, 447, 187, 63, 159, 251, 447, 127, 191, 127, 123, 127, 378, 250, 127, 123, 250, 250]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_60.zip asks9_60).drop 14) [0xc92a2d000000000000cf893a00d2ca898acda139953e410000cc89950000ce3a89410000d0a1ca89950000d1a1d345ca8996cb9541393d4229] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 383, 447, 383, 495, 495, 447, 383, 447, 495, 479, 383, 447, 383, 383, 510, 507]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_60.zip asks9_60).drop 15) [0xcd35893a0000d04145000000cead414600ca2ad041452d0000d041450000ccadcf414600cb2ec92dd041d235454a29d14939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [475, 127, 127, 255, 255, 255, 127, 255, 255, 251, 251, 479, 463, 479]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_60.zip asks9_60).drop 16) [0xca2a2d0000000000adc949b14acc450000450000cb46b1cc454ac94941352939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 255, 255, 255, 255, 255, 479, 510, 507, 479]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_60.zip asks9_60).drop 17) [0xc9] = true :=
  by decide +kernel

private theorem part18 : Tree.checks ((pack9_60.zip asks9_60).drop 18) [0x4500000045b1cc49adc92a2d00cb45cd4acc4929000000cf46b1c92a2d00000049cdcc49b14a29ca3dcb454200000045cecb45ad46cc490000b1cc49ce46cb45c92a2d00ce46cd4acb45cc492941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 254, 255, 250, 250, 250, 63, 63, 63, 62, 63, 314, 63, 62, 62, 62, 62, 62, 314]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_60.zip asks9_60).drop 19) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_60.zip asks9_60).drop 20) [0xcdad3d2900ce3dcfada1424ad3450000c929ae00c92900d8ccadce3daea142d34549460000d7add34546000000ca2a00cba1ca2a3dd7ada2d345462d000000cba1d4cba13da2d64a46d34529000000d8aeccada20000000000d2893500d135d0898d3ad5393dd8aeccada22dc92946d3454941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [351, 351, 479, 351, 383, 255, 379, 255, 127, 127, 255, 127, 254, 382, 255, 255, 506, 255, 383, 191, 191, 383, 383, 319, 319, 191, 319, 127, 383]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_60.zip asks9_60).drop 21) [0xcb2a2d00cc2eca2dc949293d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 510, 507, 383, 383]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_60.zip asks9_60).drop 22) [0xc92a2d0000b100490000ad0000ad0000a5000049caa5b1a1414529] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 255, 383, 383, 383, 383, 255, 255, 255, 510, 507]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_60.zip asks9_60).drop 23) [0xca4245c941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_60.zip asks9_60).drop 24) [0xc94541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_60.zip asks9_60).drop 25) [0xcbad4a4145000000009900008dd3993d414549000000cead41460000008d3d00009900008dd3993dca2a4145000000ccad41460000008d3d00000000d189393e8dd39900000000d29a3995890000d189398dd3993d4145492d0000004900d041c949cdc949ad464a0000009900008dd3993d41000099cf410000990000998dcf413d4ac9494529] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447, 447, 447, 447, 447, 191, 191, 191, 191, 255, 127, 127, 127, 255, 415, 415, 447, 479, 447, 447, 415, 415, 447, 447, 191, 191, 191, 127, 255, 255, 191, 191, 191, 191, 191, 191, 191, 127, 255, 255, 443, 443, 443, 443, 251, 251, 506, 251, 251, 251]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_60.zip asks9_60).drop 26) [0xc92a2d00009900008d3d0000004900469900008d000049004600004900468d993d4129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 255, 255, 447, 255, 255, 447, 447, 447, 255, 255, 447, 447, 447, 447, 447, 510, 507]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_60.zip asks9_60).drop 27) [0xc9] = true :=
  by decide +kernel

private theorem part28 : Tree.checks ((pack9_60.zip asks9_60).drop 28) [0xca42c9413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 479]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_60.zip asks9_60).drop 29) [0xc9] = true :=
  by decide +kernel

private theorem part30 : Tree.checks ((pack9_60.zip asks9_60).drop 30) [0x39000000ccc939cb2a2dccc939293a423d000039ca3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [367, 367, 506, 495, 383, 367, 367]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_60.zip asks9_60).drop 31) [0xcb2a3a3d00ca3d392d000000ce3a3d00cc3eca3d394a29000000cd3a3d00ca3d392dc92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [239, 495, 191, 251, 431, 495, 431, 255, 239, 255, 495, 191, 251]) (by decide +kernel))

theorem certified9_60 : Tree.Certified (pack9_60.zip asks9_60) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

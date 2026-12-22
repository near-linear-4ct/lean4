import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_3
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_111.zip asks9_111).drop 0) [0xca2d314a2900cb2ac92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [253, 507, 507, 255, 253]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_111.zip asks9_111).drop 1) [0xcf7d360000cb7dcc417e35cd39893e3a00000000a1410000ad0000b10049a5453a3d290000000000d136d035cd39893e3a000000ce7d36000000a1410000ad0000ad0000ada14145353a0000ce367dd235393d31ca2ac9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [500, 500, 380, 380, 380, 380, 380, 380, 380, 380, 380, 500, 500, 461, 455, 444, 444, 463, 504, 251, 251, 251, 379, 379, 379, 379, 379, 475, 475, 475, 475, 475, 443, 443, 475, 506]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_111.zip asks9_111).drop 2) [0xd6ad4a46410000d0ad4a000000e789e5393ee03dd0ad4a414500000000000000d17d36e1358939e23d3e4641000000ea89393ee03d00003900e789e5393ee03d414500000000d17d00d9953589393ee63d0000390000000000d87d36420000cd7d7e00decd7dd3957e4235893a000000d5367d42e335ea89393ee03d4500000000e996e13589393ee23dcf95db46d745414a29000000ce89393dc929000000ea89393ee03dcb2ac9294500cf950000000000d17d36e1358939e23d3ecb2a46c9290000e1353ae53900e135e789e5393ee03d4541490000000000d17d3100d9953589393e00000000df363100d29535893a000000da7d3100dd31358ace89393d0000cc2a31cf9500cf95d6adcc2a46410000d39542d0adcc2a00e539000000e78996e5393e0000d47de7893ee5393631e135e03d41450000000000e8893a313500e4350000d17d31e43589393e00000000cb2a31350000df3631e835893a000000da7d8a31e435ce89393d000000d47d3631e135cb2acf950000e23d39e13500003900000000d47d3a8936e1350000d47d36e13500e996cf95dc36e1358939e23d3e31cb2a46410000e03d3900e03de3393500003900000000d47d36e835893a000000d4367d42e335ea89393ee03d31cb2a00e539000000e78996e5393e0000d47de7893ee5393631e135e03dcb2a414549ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [421, 397, 423, 463, 391, 489, 167, 135, 143, 135, 143, 173, 143, 157, 157, 169, 233, 233, 199, 165, 167, 165, 143, 175, 167, 157, 157, 233, 233, 117, 117, 123, 151, 175, 187, 143, 187, 189, 175, 175, 159, 151, 187, 175, 191, 159, 175, 175, 191, 421, 397, 423, 463, 391, 489, 124, 124, 124, 125, 121, 185, 151, 187, 189, 61, 143, 187, 189, 159, 61, 151, 187, 189, 189, 191, 427, 411, 475, 241, 227, 185, 185, 187, 123, 185, 185, 187, 187, 187, 187, 219, 59, 59, 187, 427, 395, 411, 411, 411, 415, 395, 427, 411, 427, 411, 411, 411, 59, 155, 187, 187, 443, 171, 155, 155, 187, 187, 187, 243, 235, 187, 187, 187, 251, 251, 425, 440, 248, 248, 249, 248, 249, 249, 249]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_111.zip asks9_111).drop 3) [0xd789393ed23d95420000cb2a4941000000ce89393d000000000000cd7d89353e390000d845890000cd357d393d3a000000d78939d1453ed23d954200003900000000d67d360000db96cf9531e245353a89000000d47d3645000000cf9596d07d36890000000000e046b14ac949318a00dbcf9596cd7d89e24535393e00000000cf958900e145d6897d36000000e34ac949318a0000e34ac9497ecf9589e145353a00e34ac949e145393d412900000000000000d7893e39d23d95423a0000000000dbcf9596cd7d893e390000dccd7d7ecf958900000049e4468ace89e145393d3a4135000000ce89393d0000000000cd7d353e390000da358900e535393d3a000000d7893a0000d14535d789393ed23d9542000000ce893d3900000000dd893a3d0000d9899600cf953d393ed37d36000039000000db96cf95e2453a890000df96cf958ad589e245393e000000decd7d7ecf958ae145da893ae5393d354131cc2aca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [413, 428, 460, 412, 444, 412, 460, 428, 412, 412, 468, 484, 471, 484, 455, 484, 407, 484, 484, 484, 444, 428, 429, 399, 444, 348, 348, 316, 348, 348, 287, 316, 335, 316, 316, 316, 248, 249, 425, 473, 488, 473, 488, 409, 488, 489, 425, 411, 425, 376, 376, 459, 504, 251, 251, 475, 251, 427, 427, 427, 467, 483, 483, 459, 475, 251, 187, 251, 427, 443, 467, 475, 483, 483, 491, 427, 411, 427, 483, 491, 459, 427, 411, 411, 443, 443, 443, 347, 347, 315, 315, 347, 315, 347, 443, 315, 475, 315, 315, 315, 504, 504, 442, 442, 443, 378, 378]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_111.zip asks9_111).drop 4) [0xca2ac929492d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 255, 507]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_111.zip asks9_111).drop 5) [0xdca14146d445ad4a0000000000cf953da141000000000000cd357d39db95a1423d00000000da8995393e00000000d77d3600eca2358a39000000d97d3600dd96cf95353ace39893de6a1414a460000000000da89953e390000f0a10000cd357d393af1953d42000000000000d0a13e897e35000000cd7d3e35393a000000da893a00e97df235393ee2ad95ee3d414529000000000000ea89393e0000e1893af3393da141000000d1adf03da1420000000000d0a135893a0000e9957d00cd7df29535393eee3d4145cb2a46c92949000000ce893d3900000000000000db9539a1423d000000ce89393d000000ea893e3900e189f3393da1410000000000ef893ea1390000f19539f0a13d42000000da953e89000000cd7d89f2953e39ee3d4145463a35000000000000cc2adcad4aa1423d0000cc2a4a000000e736e435893a0000e836e3358ace89393d000000ea89393e00df96cf953d0000cf953ddcadcc2a4aa141000000000000db957e353a0000db953e39a10000f43539f195f0a13d4200d0a1cc2a00000000e0a2d0a17e350000d6367d0000e0a2d0a1cd7d3e35393ae295adee3d4145463100000000ce893d39000000000000ce893942a13d000000ce89393d000000ea893e3900e189f3393da14100000000ce89393d000000ef893e39f03da142000000d0a13e890000d0a100d1adcd7dda95893e39ee3d41453a35000000000000db953e39ae000000e736e435893a0000db95e3358ace89393d42a100000000d27dd83589393e000000e736e435893a0000e836e3358ace89393d00003900000000d67d360000e5cd7dae7ed39535893a0000d6367d0000cd7dd395aeed8a35ea89393e00cf950000d67d36000000d1addf967e00ebcd7ddf967e8aaecf9535e1893af3393da141000000ce89393d00000000da89953e39000000e736e435893a0000de95e3358ace89393d00000000db957e353a0000db953e39d1adf03da14200000000d0a17e353a00d0a139000000d0a1350000d67d36000000cd7dd1ad7eda95a2d0a135893a0000da958900e995d6367d00d57ed1adcd7df29535393eee3d41453146cb2a49ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [349, 453, 469, 453, 285, 415, 189, 453, 455, 429, 429, 461, 413, 413, 479, 399, 479, 349, 287, 287, 351, 271, 351, 157, 189, 143, 189, 159, 189, 31, 191, 189, 317, 317, 317, 413, 301, 399, 317, 421, 423, 461, 413, 319, 423, 391, 319, 415, 391, 399, 429, 399, 413, 413, 167, 189, 167, 189, 143, 151, 189, 189, 191, 157, 189, 143, 189, 159, 31, 191, 189, 127, 61, 189, 345, 425, 409, 425, 395, 427, 425, 411, 425, 185, 185, 185, 313, 425, 425, 411, 425, 185, 185, 185, 185, 185, 59, 187, 185, 459, 489, 489, 489, 125, 31, 285, 327, 343, 63, 351, 333, 351, 124, 93, 61, 349, 287, 287, 351, 271, 351, 61, 317, 124, 124, 125, 61, 61, 63, 167, 189, 167, 189, 143, 189, 63, 125, 125, 189, 63, 61, 125, 345, 361, 409, 361, 395, 427, 121, 185, 299, 287, 59, 299, 315, 425, 425, 411, 425, 185, 185, 185, 121, 185, 187, 63, 59, 123, 459, 489, 489, 489, 473, 473, 467, 441, 489, 427, 475, 441, 377, 249, 315, 441, 459, 441, 441, 443, 249, 249, 251, 347, 315, 475, 315, 347, 315, 347, 315, 315, 315, 475, 347, 475, 347, 347, 315, 475, 315, 379, 443, 315, 379, 315, 435, 427, 411, 187, 435, 427, 443, 443, 443, 315, 443, 443, 347, 347, 315, 187, 379, 315, 123, 123, 251, 251, 123, 249, 249, 251, 504, 504]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_111.zip asks9_111).drop 6) [0xca2ac9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [508, 507]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_111.zip asks9_111).drop 7) [0xca2d314a2900c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 507, 507, 255, 255]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_111.zip asks9_111).drop 8) [0xca2ac9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 507]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_111.zip asks9_111).drop 9) [0xcb2a4145000000ccad414600ca2a00000000cd7d36000000d08a3dcf897ece39353a31ca2a414549c9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [493, 493, 479, 501, 501, 479, 505, 253, 127, 255, 255, 253, 253, 253, 507]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_111.zip asks9_111).drop 10) [0xca2ac9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 507]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_111.zip asks9_111).drop 11) [0xd07d2d3631000000000000d13da142000000d2cea14aad00cea100cc2ad3ad4a3da241d54546ca290000000000cfadd13dae42a100000000000000cd7d893a0000007d0000cd7dd4893e393a8d00666d69ae0000007dd7893a00cd7dd689393da241d54546cb2ac929492d3135] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [477, 477, 477, 477, 505, 477, 477, 477, 477, 479, 477, 479, 479, 505, 505, 383, 255, 381, 383, 191, 191, 255, 508, 253, 381, 381, 255, 381, 191, 127, 255, 507, 491, 487, 507, 495, 495]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_111.zip asks9_111).drop 12) [0xca2ac9293d412d3135] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 383, 383, 507, 495, 495]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_111.zip asks9_111).drop 13) [0xca2ac9292d3135] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 507, 495, 495]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_111.zip asks9_111).drop 14) [0xca2900c929494500ca2900c9294900ca2900cb2ac92949cc7d45412d363100cd4100cd4100004900ca2900cb2ac9294945cd412d3135] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [189, 189, 191, 191, 443, 427, 485, 485, 175, 175, 175, 175, 431, 491, 487, 491]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_111.zip asks9_111).drop 15) [0xca2ac9292d313500000000ca2ac929362d31000000ca2ac929cb452d313541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [445, 507, 491, 493, 495, 507, 495, 445, 507, 431, 431]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_111.zip asks9_111).drop 16) [0xca2900cb2ac929492d3135] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 509, 507, 495, 495]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_111.zip asks9_111).drop 17) [0xce7d2d36310000000000cc2a4145ca29000000cdad414600cb2a0000990000990000993d8dcb2a4145c929492d3135] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [445, 445, 445, 445, 445, 445, 253, 127, 255, 255, 253, 253, 253, 507, 491, 487, 507, 495, 495]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_111.zip asks9_111).drop 18) [0xca2ac9292d3135] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 507, 495, 495]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_111.zip asks9_111).drop 19) [0x4900ccadd04245cd41000000cf394a2900c92949ce45cd413d0000cf393dcd4100ccadd042ce3dcd414500cb2a00cb2acf393dcd4100cb2accadd042ce3dcd414549ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [61, 189, 189, 61, 189, 189, 187, 187, 251, 187, 315, 187, 187]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_111.zip asks9_111).drop 20) [0xd54945423d00d14941000000ce3e9542000000cc9545420000cc95d44542393d000000cd95393ed04500d64ac94900d34ac94939d0453d4129000000ce3e9542000000cc953900cc95d43945423d000000cd95393ed045000000cf7d3539d04500d246d149000000d246d149378100d246d1493639d045313d41cb2aca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [252, 237, 492, 492, 189, 488, 504, 440, 412, 444, 413, 316, 316, 444, 316, 413, 285, 317, 251, 251, 411, 443, 443, 315, 315, 315, 443, 443, 443, 315, 443, 504, 249, 442, 315, 442]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_111.zip asks9_111).drop 21) [0xca2ac929492d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 255, 507]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_111.zip asks9_111).drop 22) [0xd0a14542cf41953e000000000000d6cd95963946a14a000000d1394ad3a19645420000d44a46d245413d290000000000d0a14542cf41953e00000000c92942a100c929d5a141460000c929d3a142d241453d490000000000d0a14542cf41953e00000000d5a141460000d3a142d24145353d0000d24541000000450000454146000000d0a14542cf41953e00000000000000cc2a4a9639a142000000cc2a4a39d5a141460000d139d3a142d241453d31000000000000d0a14245cf41953e46000000d5a1410000d3a142d24145463d000000d24541000000d3a1424500d5a1d24541000000d0a14245cf41953e0000000000d696cd95363942a100000000d7aecead36a239d5a1410000d139d3a142d241453d4631cb2a49ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [189, 317, 125, 237, 253, 189, 125, 237, 189, 63, 191, 189, 319, 189, 159, 159, 319, 159, 413, 413, 253, 249, 315, 249, 249, 251, 187, 319, 187, 473, 473, 127, 189, 319, 253, 253, 189, 253, 253, 127, 189, 191, 127, 253, 189, 189, 319, 349, 349, 349, 63, 127, 413, 413, 249, 319, 249, 249, 251, 505, 187, 187, 319, 473, 473, 251, 379, 251, 251, 379, 251, 251, 443, 443, 443, 475, 475, 251, 251, 443, 251, 379, 379, 443, 251, 251, 251, 379, 443, 443, 443, 475, 475, 505]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_111.zip asks9_111).drop 23) [0xca2ac9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 507]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_111.zip asks9_111).drop 24) [0xca2d314a2900c92949393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 507, 507, 255, 255, 447, 447]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_111.zip asks9_111).drop 25) [0xca2ac9292d393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 507, 447, 447]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_111.zip asks9_111).drop 26) [0xcf41464a00000000009599420000d4423ed14139d03d4a452900c9290000000095d1393ed03d41c9294549000000cead414600cc2a00000095d139d03d31cc2a41450000cb2a00cb2acdad41460000000000009599423ed03d31cb2a0000d1393100d299d395d1393ed03dcb2a414549ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 445, 441, 189, 189, 189, 189, 191, 249, 125, 253, 127, 189, 189, 249, 253, 125, 253, 127, 443, 443, 443, 251, 251, 443, 443, 443, 443, 443, 443, 251, 251, 251, 251, 505]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_111.zip asks9_111).drop 27) [0xca2ac9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [508, 507]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_111.zip asks9_111).drop 28) [0xca2a4649c9292d3e4100000000ca2a4649c9292dcb413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [477, 255, 477, 507, 477, 255, 477, 507, 479, 479]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_111.zip asks9_111).drop 29) [0xca2ac9292d413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 507, 383, 383]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_111.zip asks9_111).drop 30) [0xca2ac9292d413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 507, 479, 479]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_111.zip asks9_111).drop 31) [0xcb2acd3d3e414500000000ca2a463e410000ca2a3e0000000000cc8a39ce893196cd3d3eca2a414549c9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [445, 445, 505, 479, 479, 253, 447, 253, 255, 447, 255, 253, 479, 253, 253, 507]) (by decide +kernel))

theorem certified9_111 : Tree.Certified (pack9_111.zip asks9_111) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_3
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_110.zip asks9_110).drop 0) [0xc93d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_110.zip asks9_110).drop 1) [0xc92a414549000065002d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 507, 509, 255, 255, 509]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_110.zip asks9_110).drop 2) [0xca414500ca4100cb3dca41454900000000cc393dca412e65c92d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 443, 507, 507, 191, 255, 253, 253]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_110.zip asks9_110).drop 3) [0x2d2a0000000081393d000065002d4129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 507, 495, 495, 447, 447, 507, 510, 509]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_110.zip asks9_110).drop 4) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_110.zip asks9_110).drop 5) [0xca36c93539] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [487, 479]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_110.zip asks9_110).drop 6) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_110.zip asks9_110).drop 7) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_110.zip asks9_110).drop 8) [0xca4a290000c93136cb35494541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 487, 251, 505, 443, 443]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_110.zip asks9_110).drop 9) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_110.zip asks9_110).drop 10) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_110.zip asks9_110).drop 11) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_110.zip asks9_110).drop 12) [0xca2d314a2900c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 507, 507, 255, 255]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_110.zip asks9_110).drop 13) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_110.zip asks9_110).drop 14) [0xd242452d0000d5452dcc7d3631000049d145000049d14500ca29d049d1452d3135ce4100000000cc7d2d3631000000cb95cd3a2d31350000ca2d31000000cb953a350000cc7d3600cb95cd3a35ca2d314a290000c929d43631d03549cf45ce413dd339] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [167, 171, 27, 163, 171, 43, 171, 171, 187, 187, 15, 185, 169, 165, 171, 167, 171, 173, 171, 171, 171, 171, 391, 395, 423, 423, 427, 427]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_110.zip asks9_110).drop 15) [0xda4542000000d4953eda454235390000ce9542000000cc7d3ace95423500dc4900dc49ce95da4542393d0000db463900db4600db46393dd845d9494100000000d245954235000000d4953eda4542000000d495cc7d313e00cc7d00cc7dd4953eda45423539000000d17d3ace954200ce9500d63100cc7d00e0c9494acc7d45ce95423a35dd393d00000000deb14ac9493135d84500cd7d0000cf95cd7d363e000000deb14ac94931cc7d0000db46deb14ac94900db4600db46deb14ac949313e35d8453900ce950000ce95d17d363a0000df4ac94931ce9500db46df4ac9493a35d845dd393d41290000000000d2459542313500000000d4953ecd7d36310000da45420000d495cc7d3e00cc7d00cc7dd4953eda4542313539000000ce95d37d36310000ce954200ce95d63a3135000000000049adb1da453500d536d03531000000000049adb1350000d536d035b131ce95da4542393d000000db46d949d8453d390000000049db463ad8453d0000cc7dcf953ed8450000b1db46d949d8453d39350000cf9535d8450000ce95d73a36000049db46ce95d63a35d8453d000000cf953ecd7d3600db46d949cc7d00db46d949cc7dcf953e35d84500db46d949d845d536d0353d393141cb2aca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [228, 156, 157, 388, 389, 420, 140, 141, 396, 420, 396, 428, 248, 249, 392, 424, 168, 169, 424, 424, 233, 488, 488, 292, 60, 56, 56, 56, 57, 297, 292, 56, 56, 56, 57, 297, 268, 296, 297, 261, 420, 425, 284, 412, 284, 316, 424, 297, 261, 389, 420, 425, 428, 269, 301, 425, 428, 251, 155, 395, 387, 419, 395, 187, 251, 187, 171, 155, 187, 395, 387, 419, 395, 171, 187, 427, 427, 59, 283, 299, 267, 267, 299, 299, 283, 411, 283, 299, 315, 299, 427, 299, 427, 283, 315, 427, 248, 185, 185, 425, 312, 312, 282, 267, 314, 298, 299, 314, 442, 314, 426, 299, 426]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_110.zip asks9_110).drop 16) [0xc949452900ca29000000000000cf3a41353d000000ce3e354100cd36cc353d394531cb2ac929492d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [485, 444, 492, 444, 492, 444, 492, 429, 252, 504, 253, 251, 251, 506]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_110.zip asks9_110).drop 17) [0xca2ac9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 507]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_110.zip asks9_110).drop 18) [0xde41450000000000e1a13d464100dfa1de41454200000000d7a1423d000000d9a2393dd7a14146d245ad4a000000dfa145420000e04a46de4541000000d5953ece7d36000000000000cd7dd595a1463e4a00dfa10000cd7dd5954adfa13e45420000e1a1e04a46de4541353900cf95db3a000000e49645420000e04a46de4541cf95db3a3500004500000000cf9546a196000000ce7d36e235960000cf959600d3ade4cf95e4cf95d631ce7d36e2359646a14ada454200e04a00cf95e1a1e04a46de4541393d29000000dfa145420000e1a146de454100cf95db3a000000dfa1450000e1a146de454142cf95db3a353d000000d5953ece7d36000000000000d0add595ae3ec92942a14600000000cd7dd595ae3ec929e1a14641000000e3a23ec929dfa142de414535000000c929964200c9294100c9290000c929ae0000ce7d3600d8aed0ad35cb2ac92942a100cb2ae6a2c929e1a14146da453d39490000db3a3d00ce7d000000e1a14641da45ca29000000e1a14146da45cb2ac929493d3900000000dfa14245490029000000e1a149002946de454100cf9500cb2acf9549ca29db3a3d000000dfa142450000e1a146de4541000000e1a1410000dfa142de414546cb2a49ca290000000000cf9500d7adcc2a4a9646a1420000cf9500e5adcc2a4ae1a14641da4500004100000000cf9596d8aed0ad42a100dcaed0ade6a2e1a14146da45cb2a49ca293d3935000000dfa142450000e1a146de454100db3a00d47dcf95db3a36000000dfa142450000e1a1de454641cf95db3a353d000000dfa142450000e1a146de45410000de454100004500004541d5953ece7d36000000000000d7ad4ad595a146423e000000cd7dd5953edfa1424500000000dd95adcc2a4ae1a146de454135000000000000cc2a4a9646a142000000cc2a4ae1a14641da45d636d1353d39ca290000000000cf9539963d420000cf953d41000000dfa1424500e1a1de454100db3a00d47dcf95db3a36000000dfa1424500e1a1de4541cf95db3a353d0000e1a1410000dfa142de41450000de4541000000dfa1424500e1a1de4541d5953ece7d3600000000cd7dae00d8d0add595ae3e42a100cd7d0000d0adcd7dd595ae3ee1a14100d0ad00cd7d00cd7dd595e3a23edfa142de41453500d636d1350000d0adae00d8aed0add636d13542a100e6a2d636d135e1a141da453d3946cb2ac92949312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [229, 101, 61, 127, 167, 157, 157, 317, 29, 61, 157, 61, 157, 319, 61, 189, 135, 135, 271, 135, 389, 389, 167, 303, 167, 167, 141, 141, 271, 141, 453, 485, 173, 173, 303, 173, 125, 125, 125, 61, 127, 63, 127, 229, 229, 103, 229, 229, 103, 103, 167, 47, 61, 61, 61, 125, 29, 61, 317, 61, 63, 189, 63, 63, 61, 325, 325, 325, 15, 389, 389, 167, 111, 167, 303, 167, 141, 95, 141, 287, 141, 453, 485, 173, 63, 173, 319, 173, 121, 121, 127, 57, 185, 121, 121, 248, 121, 121, 248, 121, 121, 121, 185, 59, 169, 299, 169, 169, 107, 169, 111, 169, 303, 169, 457, 457, 427, 175, 425, 303, 427, 175, 431, 175, 425, 233, 233, 235, 233, 123, 233, 483, 491, 491, 249, 121, 241, 227, 59, 379, 187, 123, 123, 379, 379, 187, 187, 315, 155, 123, 187, 123, 59, 123, 187, 315, 187, 123, 451, 451, 483, 395, 123, 395, 395, 411, 459, 427, 123, 427, 427, 443, 123, 251, 379, 123, 379, 179, 171, 123, 123, 251, 251, 127, 315, 315, 91, 123, 347, 395, 315, 459, 123, 123, 283, 187, 315, 283, 187, 123, 315, 123, 315, 451, 451, 483, 59, 123, 427, 427, 443, 249, 185, 185, 187, 123, 185, 249, 248, 248, 376, 123, 248, 315, 248, 248]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_110.zip asks9_110).drop 19) [0xd1953e0000cc7dd13e95413539000000d3313a350000cd7d36000000000000d6aed5adb14ac949a24500000000d445ad460000d5ad46d445b14ac949a19600d096ce954135393d4229000000000000d1953e0000cc7dd13e954135390000d33a3500d236cf35393d4231cb2aca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [485, 492, 492, 476, 380, 380, 317, 492, 492, 319, 504, 379, 251, 251, 251, 251, 255, 251, 251, 251, 251, 443, 443, 379, 499, 491, 491, 491, 491, 475, 379, 379, 379, 491, 491, 379, 506]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_110.zip asks9_110).drop 20) [0xcd7d3631000000cc7d00ca2900cb2ac929493e2d31353900000000d07d2d3631000000ce95d23a2d3135000000d136cf35312d0000ca2d3100d33500d136cf35ca2d314a290000d136310000cf312d35cb2ac92949393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [249, 251, 231, 251, 491, 491, 251, 251, 231, 249, 251, 399, 443, 427, 423, 443, 431, 491, 189, 189, 415, 443, 427, 423, 431, 491, 431]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_110.zip asks9_110).drop 21) [0xcc7d3631000000cb7d00ca2ac9293e2d31353900000000cf7d362d31000000cd95d13a2d3135000000cc7d3600000000b10049a1410000a10000a141a535290000d036ce3531ca2ac9292d393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [485, 504, 379, 379, 379, 379, 251, 251, 251, 379, 379, 499, 491, 506, 399, 443, 427, 423, 431, 443, 491, 444, 415, 443, 427, 423, 431, 491, 431]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_110.zip asks9_110).drop 22) [0xcd3d7d3a000000ca2900000000954145c92949000049000049dd4641d3453d3a2d0000db45ca29da492dce7d363100d549002900d5490029cc7d0000004641000000dd46414a29d549d3453d3a00000000d241464ad74529d549000000000041464ad74529d549cc7dd03d3a000000cfad4146d745ca29d5490000004146d745ca29d549cc7dd03d3a2d3135000000cb2a312d0000cb2a2d000000dc3d3500d14acb2a312dadd441460000ca2d310000ca2d31d44146d94a29d649d84539] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [251, 251, 251, 251, 252, 233, 235, 249, 125, 123, 125, 121, 123, 141, 205, 79, 77, 205, 79, 395, 203, 91, 219, 457, 203, 91, 219, 457, 107, 171, 235, 169, 107, 171, 459, 457, 459, 457, 197, 451, 103, 103, 167, 167, 423, 423, 231, 231, 485, 455, 483, 491, 459, 491]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_110.zip asks9_110).drop 23) [0xcd7d3d3a350000cb2a4939000000d2367d3a0000cd7d00d131cd7d3d3a350000ce7d360000d031d945ce7d363d0000004900000095dc3d3ed5adc949b14a000000490046990000000000d846b14ac9493195d6993e00dc4ac949db463d41d94535392900000000009900d49941d9453d39350000cf7d360000cd7dd13d3a350000ce7dd03d3600000000000099953e4900004ad349adb1d9450000000000003dda993e47b14900000000ad00d7b14995d699db3d3e46d94541353931cc2aca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [188, 188, 189, 444, 444, 188, 188, 188, 252, 253, 252, 252, 253, 188, 188, 188, 189, 253, 252, 484, 484, 460, 460, 453, 485, 440, 440, 440, 488, 488, 489, 255, 251, 187, 251, 427, 443, 443, 187, 187, 443, 187, 443, 443, 251, 251, 251, 483, 483, 483, 491, 459, 459, 459, 491, 459, 491, 504, 504, 474, 490, 459, 490]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_110.zip asks9_110).drop 24) [0xca2ac929492d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 255, 507]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_110.zip asks9_110).drop 25) [0xcb2a464900293d393500000000d23d3a350000cc2a4a000000d13d3600cfa1cc2a35ad453946ca2900000000d23d3a350000d13d36000000000000d39699d4953ece3dae41a100d0aecdad453539cb2ac9294649312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [381, 445, 447, 445, 383, 253, 253, 493, 487, 493, 463, 493, 383, 253, 493, 487, 381, 253, 127, 493, 463, 493, 255, 507, 505, 255, 505, 491, 491, 507, 507]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_110.zip asks9_110).drop 26) [0xca2d314a2900cb2ac92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [253, 507, 507, 255, 253]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_110.zip asks9_110).drop 27) [0xca2ac9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 507]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_110.zip asks9_110).drop 28) [0xca3d41450000c92d31290000cd3631cb35cc3949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 507, 507, 447, 191, 253]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_110.zip asks9_110).drop 29) [0xca2ac9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 507]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_110.zip asks9_110).drop 30) [0xe03d4200ddcfa1a241d245ad4a4600000000d6ad3a4a46000000d24aad3a45000000cfa1a2000000dfa2cfa1ae3ad6ad4a000000d4893ecfa13a00d5a2d24acfa1ad4546410000e44a46e245e1413d2900000000dca1d0adae00d9aed0ad450000c9290000390000cd7d7e00cd7d39350000e631350000e6313539d4893ea2cfa1ae000039e335000039e335d4893ecfa145413a000000ce89c92900ce89d8a1c92942aee2453ae1413d4649000000390000ce898a00ce89393d3a000000000000daad4a42a1000000cc2ae0ad4a423d00cc2a0000cfa1a200cfa10000cfa17ed43e8900cfa100dda2cfa1d43e89394aade13d41e345463a35000000cc2a4a000000cc2adaad4aa100d8a100cc2ae0ad4a3d420000cc2ad1ada1e23d450000cfa1a2cc2a00ddcfa1a200cc2addcfa1a24aad00cfa1cc2a00d24acc2ad5a2cfa1ad45e13d4146310000000000ce898a3d0000ce893d393a000000ce893d000000ce893dae00dcd0adaed83d42a100cfa10000cfa17ed43e8900cfa10000cd7da2cfa1d43e8939e13d41e3453a35000000d0ad3aae0000000000d77d360000000000decd7d00666d69a27e8a35e539ae423ace893d000000d0ad3a00d0adce893dae0000dcd0ad3aaed83d42a100000000d77d360000cfa100cfa1d4893e7e0000d37e3ecd7d3935a20000d4893e000000d43e89390000d4893e00db8939d77d360000cfa1d4893ee6cfa1e6cfa1d4893e7ee6cfa1e6cfa1d489d37e3ecd7d3935a2ae3ae13d410000d0ad3ae23d00000039e335d9ae3ad0ade23da100000039e3353a00e33500e33539d4893ed5a2cfa1e13d41453146cb2a49ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [173, 173, 157, 143, 223, 349, 349, 351, 61, 223, 413, 477, 453, 453, 455, 453, 485, 453, 189, 189, 349, 349, 317, 317, 351, 373, 373, 127, 461, 463, 381, 61, 61, 223, 127, 185, 185, 185, 189, 159, 173, 151, 143, 63, 189, 159, 61, 223, 127, 409, 187, 425, 425, 463, 425, 379, 185, 185, 127, 185, 185, 459, 489, 489, 489, 491, 489, 491, 125, 252, 124, 253, 127, 124, 127, 125, 61, 124, 125, 125, 125, 61, 125, 127, 125, 187, 425, 425, 463, 425, 121, 127, 376, 121, 121, 121, 377, 123, 59, 59, 123, 459, 489, 489, 491, 489, 489, 491, 187, 187, 379, 475, 427, 427, 411, 411, 427, 427, 427, 427, 411, 411, 475, 411, 411, 251, 379, 379, 315, 379, 475, 123, 123, 379, 251, 315, 315, 475, 123, 379, 475, 123, 251, 379, 123, 379, 475, 379, 475, 379, 379, 251, 377, 123, 504, 504, 251]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_110.zip asks9_110).drop 31) [0xca2ac9292d3a00cc890000ca2ac9292d423d0000ca2ac9292d00000000d07d360000ce7d36393ad1352900000000cd7d3600cf7ecb7d353a0000cd7d36d2353931ca2ac9292d3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [500, 500, 476, 500, 500, 461, 504, 499, 499, 499, 499, 491, 506, 380, 379, 380, 379, 319, 381, 379, 479]) (by decide +kernel))

theorem certified9_110 : Tree.Certified (pack9_110.zip asks9_110) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

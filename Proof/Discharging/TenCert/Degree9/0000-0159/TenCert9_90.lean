import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_2
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_90.zip asks9_90).drop 0) [0xcb41454aca492a00004900cd42cc3d45cb41292e000049cb41c9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [251, 251, 447, 191, 191, 251, 251, 251, 507, 507]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_90.zip asks9_90).drop 1) [0xcb954a45423d0000cd4ac9493dcc45412e2900ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 255, 447, 383, 255, 447, 383, 447, 507, 507]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_90.zip asks9_90).drop 2) [0xcd4acc45c9492e2900ca292d3e4100cb413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 507, 255, 507, 507, 479, 383]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_90.zip asks9_90).drop 3) [0x3d42000000008d003d2e2900c9292d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 479, 479, 479, 507, 507, 479, 383, 383]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_90.zip asks9_90).drop 4) [0x2d000000d2adda41464a2900002dc9294900d44100d44149000000d642d53dc9494ad4412e2900d44100d44149ca292d45000000000041464a0000ce354a452900c92900c929d44145490000d441450000d3ad4a0000d642d4414a45cc492a00000000953ed8419900d642d44145ce35292e000000414600000041464900d642d44100d642d4414945ca292dcf3d3a0000d44145000000d2adda41464a00d44100d73ed441cb3d4a45290000d94146c92900d73ecb3dc929d4414549000000d94146490000d73ecb3d49d441450000d3ad4a00d4410000d73ecb3d65d0add4414a45cc492a00000000d7cb3d95ad3eda4146000099d7cb3dd7cb3d953edb414ac94900d73ecb3d00d642d73ecb3dc9494ad44145292e000000cd2aadda41460000d1add941464900d73ecb3dcd2ad44100d73ecb3dd4414945ca292d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [187, 191, 123, 123, 251, 123, 123, 447, 191, 191, 447, 191, 127, 191, 127, 187, 248, 250, 122, 250, 443, 251, 251, 251, 251, 443, 251, 251, 443, 251, 123, 123, 251, 249, 249, 175, 175, 171, 235, 111, 171, 235, 111, 399, 399, 415, 415, 399, 175, 234, 107, 235, 235, 235, 235, 235, 459, 235, 427, 235, 123, 251, 489, 203, 203, 399, 207, 459, 203, 203, 203, 203, 79, 79, 207, 203, 203]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_90.zip asks9_90).drop 5) [0xcf3d3a0000000000000041460000b1d34145ad65cc492e2a390000cf3d3a00000000000099cb3db1954a3e00d63ecb3d4500d54ac949d3454139000000003d999500003dd94245d24100000000459942d241ce35cf3d3a0000990000ad000000d1964299cb3d00d8cb3dadc949d8c949d099cb3db1954a3e00d942d63ecb3d45d241392e290000cf3d3a0000000049adb10000003dd442ad450000004599000049d746d3453ecb3d4139cd2aca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [250, 251, 442, 442, 443, 442, 442, 250, 250, 250, 250, 251, 490, 459, 447, 255, 447, 447, 447, 255, 255, 447, 447, 399, 399, 415, 415, 399, 415, 399, 399, 399, 415, 251, 443, 443, 443, 251, 443, 251, 443, 491, 475, 250, 250, 250, 250, 251, 250, 504, 506, 506, 490, 459]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_90.zip asks9_90).drop 6) [0xcb3d3a000000cead4a0000cca1cd4aad45c9494639292e00ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 255, 383, 383, 255, 383, 495, 479, 507, 507]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_90.zip asks9_90).drop 7) [0xcb3d3a0000000095003da5450000a50000a545a1ca2d392e294a00c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 383, 383, 383, 383, 447, 447, 447, 383, 383, 495, 479, 507, 255, 255]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_90.zip asks9_90).drop 8) [0xca3ac9393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 447]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_90.zip asks9_90).drop 9) [0xdb3e4235390000cf893a000000df2e2a35d042393d000000d2893a000049d9cc4546393ecb3d00cd4900000045e2cc45ad46cd492e2a4100000000db3e4235390000cf893a00000045e04ac94935d042393d0000000000d7b1e2ad4a46cc45c94935390000d535d2893a00da4ad946cc45c949393ecb3d41000000d1454200d43ed335893adc39000000d84ac949cc458900d84ac949cc45d389353adc39de3e41dd3d2e2900ce2a000000db3e4235ce2a390000ce2acf893a000000000045b1add64935d042ce2a393d00000000e1cc45ad46d64935390000d535d2893a00d649d9cc4546393ecb3dce2a41ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [250, 458, 458, 218, 219, 474, 474, 122, 122, 122, 123, 346, 458, 459, 346, 346, 346, 346, 207, 223, 463, 463, 351, 271, 287, 335, 255, 459, 459, 251, 219, 219, 475, 475, 123, 251, 347, 459, 475, 347, 347, 347, 347, 250, 250, 250, 504, 250, 251, 490, 459, 474, 378, 378, 346, 458, 459, 346, 346, 346, 346]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_90.zip asks9_90).drop 10) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_90.zip asks9_90).drop 11) [0xd23e3941d03d00000000d23e3941d03d460000450000d23e460000cca146d23e3941d03dcb492a00000000cf35893a460000c949d1450000cead4ac949d14535463900cca1d23e00000000cead4ac94946d14535cca1d23e3941d03d292e000000000045000000d342a1ae0000cdada1454935394600d23e00cca1d23e3941d03dca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [411, 475, 347, 159, 159, 159, 383, 347, 347, 475, 475, 383, 287, 63, 319, 415, 415, 351, 127, 351, 383, 479, 415, 479, 383, 411, 127, 475, 127, 347, 347, 475, 475, 475, 251, 475, 475, 475]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_90.zip asks9_90).drop 12) [0xcda1cb89352e2900c9292d42393d000000cf353e3900000000ce35cc893ad0392e2900ca2ac9292d3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [506, 463, 463, 507, 506, 351, 351, 351, 379, 319, 351, 507, 379, 383, 351, 383]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_90.zip asks9_90).drop 13) [0xcf413e3900000000000000cbad4500000000ada1ce4546a50072cc717975313539cd413dca2d2e294a00c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 503, 383, 383, 383, 383, 383, 383, 503, 503, 503, 479, 479, 479, 447, 479, 507, 255, 255]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_90.zip asks9_90).drop 14) [0xd03a893e0000cc8900cf35cc89413e39000000ad450000ce35cd893a410000a10000a10000a1ad450000b100490000b10049a10000490000b10049ad00000049d1a5b10000d2b14ac949ada14541393d2e2900cb2aca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [506, 127, 255, 127, 127, 383, 127, 127, 255, 127, 127, 127, 127, 255, 127, 127, 255, 383, 383, 383, 383, 383, 383, 463, 463, 351, 351, 351, 415, 415, 415, 479, 415, 479, 507, 506]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_90.zip asks9_90).drop 15) [0xce4641000000d9893ad1393ed03d454a290000c929450000c92900d789d139453ed43d41490000000000d789d1393ed03d494145000000d3464100cdadd241454acb492a00000000d9893ad139d63d3e4ac9490000d842d139d03d3e000000d9893ad842d1393ed03dc9494a45d541292e00cf4100cc2acf414500cf4100000000d9893a42d1393ed03dcf414549ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [175, 159, 159, 191, 251, 251, 251, 415, 415, 415, 191, 191, 191, 191, 447, 255, 250, 251, 251, 250, 491, 443, 251, 251, 251, 491, 251, 443, 251, 251, 491, 491, 443, 251, 251, 251, 505]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_90.zip asks9_90).drop 16) [0x3d0000cc898a00cc893d39000000d3963539000000cc89d44535393d0000d1893a00d2cc89ce458a39cf3d95423e0000000000d74ac949963a890000d74ac9498a390000cd95d03a8900d64ac949393d3ed545412e2900cb2aca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [506, 255, 463, 431, 255, 447, 255, 479, 431, 431, 447, 447, 431, 415, 319, 351, 351, 351, 351, 351, 319, 319, 447, 319, 319, 447, 507, 506]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_90.zip asks9_90).drop 17) [0xd8ad4acb492a000000ce95413d00000000cfa1453e410000e045413d00000000d69542450000d43546d69541d53d3e893a00000000450000000000c949ae424a8a0000c94942450000000000d7a1c949ae424a8a00000000d24aad8ac949424535950000d3ad0000cd898ad1a1d3ad954ac94900000000d24acfa19635ad0000ddcd894a8acfa1dcad95c9494541463e00004500000000d7954ac949a146cd890000d24aade395c949454200004900ce9500dfa2cd89dea14ac94946e045413d39292e0000000000cc2a4aa141000000e3953d42000000dcad953ee03d414546000000000000e1893a000000d0add195ae8a3900db890000d0adda96aece95393d3ea14100000000d7953ee23d42a100000000d6893a9500d0ad00d9a2cfa195393ee03d41454649ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [251, 379, 491, 463, 475, 415, 351, 447, 379, 251, 379, 383, 431, 379, 383, 447, 431, 415, 447, 251, 251, 255, 379, 379, 415, 379, 379, 383, 251, 251, 251, 251, 255, 191, 127, 127, 127, 127, 383, 319, 255, 447, 383, 319, 319, 127, 447, 127, 351, 351, 383, 319, 447, 383, 127, 127, 383, 447, 319, 127, 383, 319, 255, 447, 351, 319, 351, 383, 319, 255, 447, 351, 351, 383, 415, 479, 383, 479, 447, 415, 479, 431, 431, 431, 431, 479, 415, 463, 463, 463, 506, 506, 507, 507]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_90.zip asks9_90).drop 18) [0xcbc949ad464a0000000000000000008999953ece3d0072cc71797531c9494acd4145292e00ca292d3539] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 503, 447, 447, 447, 447, 447, 503, 503, 503, 255, 383, 383, 255, 507, 507, 479, 479]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_90.zip asks9_90).drop 19) [0x2d00000045d2c9494aca2d2e2900000000d2c949b14a2e2900ca292dcf45ce3d4200000000000000b1cb45ad4665cc492e2a000000d0add1b1464acb45c94900d346d24ac949cb452e29000049d4cb4546cd2aca292d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [250, 251, 255, 255, 251, 251, 250, 250, 250, 251, 504, 506, 506, 315, 63, 127, 379, 315, 63, 127, 379, 315, 315]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_90.zip asks9_90).drop 20) [0xcd4ac94946cc45a142000000cbad4acf3dc94946ce4541292e00ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 383, 383, 383, 255, 383, 447, 447, 507, 507]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_90.zip asks9_90).drop 21) [0xca2e29c92d4541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 447, 447]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_90.zip asks9_90).drop 22) [0xcbc949ad464a0000cc41000000399500008d0000008dcc413995893d4ac94945292e00ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 447, 447, 479, 447, 447, 479, 479, 447, 447, 255, 383, 383, 255, 507, 507]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_90.zip asks9_90).drop 23) [0x45cd42cc41ca2d2e294a00c929493a3d00cb3d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 255, 383, 383, 507, 255, 255, 495, 447]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_90.zip asks9_90).drop 24) [0xb1004942a1cc4100000049000041ad00000049d0a5b10000cfb14ac949adcc41a142452e2900cd2aca292d3a3d00ce3ecb3d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 506, 127, 255, 127, 127, 383, 383, 383, 127, 127, 383, 127, 127, 255, 383, 383, 507, 506, 495, 431]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_90.zip asks9_90).drop 25) [0xc941000049ca45c9413dcb39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [175, 175, 431]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_90.zip asks9_90).drop 26) [0xcc954200000000d44ac9492e2900ca292d3ace45413d000000cd3e454200000000d54ac9492e2900ca292d3ece454100002d000000d1c949b14ad345ca2d2e2900002d000000d1c949b12e4a29cc95d345420000d0ce45462ecf4900d046cf49ce45cb2a2d000045d14ad2ca2d2ec94929413d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [251, 251, 251, 251, 505, 63, 379, 127, 315, 315, 63, 127, 379, 315, 315, 427, 191, 443, 427, 431, 431, 431, 319, 427, 191, 443, 427, 431, 303, 319, 431]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_90.zip asks9_90).drop 27) [0xce3a3d000000000000d0a1453e420000d2a146cf4541292e00ca292d00000000ccad4acb492a00004500004900d4c9494aa1cd454200004900d2a1d14ac94946cf4541292e000000d2a14641cd45d349ca292d3d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [251, 255, 251, 255, 127, 127, 255, 191, 191, 319, 319, 506, 506, 507, 507, 491, 431, 383, 431, 431, 431, 447, 491, 507, 495, 495]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_90.zip asks9_90).drop 28) [0x4641ca453d3a000000000049cb414a00cd3ecb4145292e00c9292dcc3d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [491, 447, 239, 239, 255, 491, 507, 431, 367, 431, 495, 495]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_90.zip asks9_90).drop 29) [0x9900ca9941cb452e2900c9292d3d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 447, 447, 447, 507, 507, 495, 495]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_90.zip asks9_90).drop 30) [0xd242893e0000d13ed34589393a00000000d44acc45c9498ad0893e00d44acc45c94900d44ac949cc45cf7dd03e89393a4100000000000045d4c9494a8a357d000045d4c9494a39ce423acb413d2e2900cd2aca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [506, 127, 255, 127, 255, 495, 351, 351, 479, 223, 239, 239, 495, 463, 495, 319, 367, 351, 367, 351, 479, 507, 506]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_90.zip asks9_90).drop 31) [0xcc7d468939000000cd893e0000cba1cd3e8939cf4546410000d14ac94946d045ce413d3a292e00ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 255, 383, 447, 495, 495, 479, 383, 479, 383, 447, 479, 495, 507, 507]) (by decide +kernel))

theorem certified9_90 : Tree.Certified (pack9_90.zip asks9_90) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_2
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_91.zip asks9_91).drop 0) [0xcf41454acb492a0000d13d4ac94900000000ccadd242893e39ce3d45d041292e000049cd41ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [251, 251, 319, 431, 447, 431, 191, 255, 251, 251, 251, 507, 507]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_91.zip asks9_91).drop 1) [0xce89393ecc3d954200000000d24ac949cf4589393e000000cd96cb958900d14ac949d045393a3d412e2900ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 255, 479, 495, 495, 255, 495, 495, 447, 447, 447, 447, 383, 383, 507, 507]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_91.zip asks9_91).drop 2) [0xcd9542450000d0a14600c949cd954541893e3900000000cc95454200cea1d14541890000cb8900c949d2954542000000cb89cfa14ac94946d14541393d3a292e00ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 447, 255, 383, 383, 447, 447, 447, 479, 447, 447, 495, 383, 447, 383, 383, 447, 447, 495, 447, 495, 495, 507, 507]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_91.zip asks9_91).drop 3) [0x393e00008100393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 495, 495, 447, 447]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_91.zip asks9_91).drop 4) [0x81cd393e000000000000a10041000000ad0000adcb41a142453a81ca392e2900cc2ac9292d3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [506, 367, 367, 367, 367, 383, 367, 367, 383, 495, 495, 507, 506, 431, 495, 415]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_91.zip asks9_91).drop 5) [0xce3d4a45cd41290000ce3d45cd41490000cd41450000cd4100ccadcd41454acb492a000000cf393d4ac9490000000081393ed042ce3d45cd41292e0000ce3d450000ce3d4549cd41ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [187, 191, 187, 191, 431, 431, 447, 447, 191, 191, 255, 250, 191, 250, 251, 251, 443, 251, 443, 251, 251, 505]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_91.zip asks9_91).drop 6) [0xcc42953e000000cf45420000cf454281393d0000000081393e0000ce4ac94900ce4ac94981393dcd45412e290000000081393d00cb2a41ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [506, 491, 491, 431, 443, 255, 255, 431, 431, 431, 447, 447, 431, 319, 431, 319, 431, 447, 319, 447, 507, 506]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_91.zip asks9_91).drop 7) [0x81ca39953e00000081393d292e00c9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 495, 495, 495, 495, 495, 479, 479, 507, 507]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_91.zip asks9_91).drop 8) [0xcbc949ad464a00008100000041003e813945292e00ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 495, 447, 447, 495, 495, 495, 383, 383, 255, 507, 507]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_91.zip asks9_91).drop 9) [0xd046cf4acc45c9492e2900cd2aca292d3e4100002d00ce4229cb413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [351, 475, 475, 506, 255, 507, 506, 479, 351]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_91.zip asks9_91).drop 10) [0xc9413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_91.zip asks9_91).drop 11) [0x490000cc42ca3d4a453ecb41292e00c9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 447, 255, 255, 255, 447, 507, 507]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_91.zip asks9_91).drop 12) [0xcb3d45ca41292e00c9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 447, 447, 507, 507]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_91.zip asks9_91).drop 13) [0xd841464a2900c9294900000000d442d33dc9494ad2412e2900ca292d450000000000d2414a45cc492a0000003ed6419900d442d24145ce35292e00004900d24100d2414945ca292dcf3d3a00000000d841464a0000d53ed241cb3d4a452900c92900c929d24145490000d241450000d1ad4a0000d0add2414a45cc492a0000d841460000003dd5cb3d953ed9414ac94900d53ecb3d00d442d53ecb3dc9494ad24145292e0000d841460000d741464900cd2ad24100d53ecb3dd2414945ca292d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 251, 251, 127, 251, 127, 447, 191, 191, 191, 191, 255, 255, 250, 250, 123, 251, 251, 251, 251, 251, 443, 251, 251, 251, 251, 505, 235, 235, 235, 235, 415, 399, 447, 415, 235, 235, 235, 491, 491, 459, 415, 223, 475, 459, 207, 207, 95, 223, 207]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_91.zip asks9_91).drop 14) [0xcd35ce3d3a000000003d000049d2c949cf99cb3db1954a3e00d13ecb3d45d041392e2900cc2aca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [506, 447, 255, 255, 447, 447, 255, 447, 463, 463, 507, 506]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_91.zip asks9_91).drop 15) [0xd042393d00000000d8cc45ad46cd492e2a41000000d042393d000000d1893a00d446cc45c949393ecb3d41000000d33e893ad539000000d235893ad539d73e41d63d2e290000ce2a390000cf893a00d042ce2a393d000000d1893a000049d4cc4546393ecb3dce2a41ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [250, 251, 490, 459, 474, 378, 459, 463, 378, 347, 479, 463, 479, 351, 335, 351, 251, 491, 475, 475, 379, 475, 379, 250, 251, 506, 506, 378, 474, 378]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_91.zip asks9_91).drop 16) [0xcf3e3941cd3dcb492a000000c949ce4546390000cca139cf3e41cd3d292e000000cf3e3941cd3dca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [475, 475, 475, 415, 479, 351, 383, 479, 475, 475, 475, 507, 507]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_91.zip asks9_91).drop 17) [0xca893acb392e2900c9292d3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 495, 479, 507, 507, 383, 383]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_91.zip asks9_91).drop 18) [0xca89413e39000000cb893a41000000ad450000a10000ad0000ada14541393d2e2900c9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 383, 383, 383, 383, 383, 383, 383, 383, 383, 495, 479, 479, 447, 479, 447, 479, 507, 507]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_91.zip asks9_91).drop 19) [0xcf41454acb492a000000ce39d13d3e4ac949000000d242ce393ecd3dc9494a45d041292e0000cc41450000cc414549ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [251, 251, 251, 251, 415, 447, 255, 191, 447, 255, 251, 251, 251, 507, 507]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_91.zip asks9_91).drop 20) [0xcf893a0000cb89cc458a39cd3d95423e0000000000d24ac949963a890000d24ac9498a390000ce3a8900d14ac949393d3ed045412e2900ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 255, 495, 447, 255, 447, 255, 479, 447, 447, 447, 447, 447, 447, 447, 383, 383, 447, 507, 507]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_91.zip asks9_91).drop 21) [0xce9541cd3d3e893a0000000000000000c949ae424a8a0000c949424595000000ccad954ac9490000cfad95c9494541463e0000cb8900d295c9494542000000cb89d0a14ac94946d145413d39292e00ca292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 447, 255, 383, 383, 447, 447, 383, 383, 383, 383, 255, 383, 383, 383, 383, 383, 255, 447, 479, 383, 447, 479, 479, 479, 495, 495, 507, 507]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_91.zip asks9_91).drop 22) [0xce45cd3d42000000d046cf4ac949cb452e2900cc2aca292d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [506, 255, 507, 506, 319, 319]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_91.zip asks9_91).drop 23) [0xa10041000000ad0000adcb41a142452e2900c9292d3a3d00ca3d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 507, 383, 383, 383, 383, 383, 383, 383, 383, 507, 507, 495, 447]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_91.zip asks9_91).drop 24) [0xca45c9413dcb39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 431]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_91.zip asks9_91).drop 25) [0xcd45413d0000cd45410000cc95cf45420000cb2a2d00ceca2d2ec94929413d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 506, 506, 319, 319, 431, 431, 431, 431, 495]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_91.zip asks9_91).drop 26) [0xcec9494aa1cb45420000cd4ac94946cc4541292e00ca292d3d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 255, 383, 255, 447, 447, 507, 507, 495, 495]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_91.zip asks9_91).drop 27) [0xc93d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_91.zip asks9_91).drop 28) [0xcd893e0000cc7dcd3e89393a410000cb423aca413d2e2900c9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 383, 479, 479, 495, 495, 479, 495, 383, 507, 507]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_91.zip asks9_91).drop 29) [0x4900000000cc42893e39ca3d45cb41292e00c9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 447, 447, 447, 447, 255, 255, 507, 507]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_91.zip asks9_91).drop 30) [0x393e000000008100392e2900c9292d3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 495, 495, 495, 507, 507, 495, 447, 447]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_91.zip asks9_91).drop 31) [0xcb41454aca492a00004900cd42cc3d45cb41292e000049cb41c9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [251, 251, 447, 191, 191, 251, 251, 251, 507, 507]) (by decide +kernel))

theorem certified9_91 : Tree.Certified (pack9_91.zip asks9_91) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

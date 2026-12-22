import TenMask
import DFlat.Cartwheel.AllWords10
import NineAsksPack10_0
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack10_6.zip asks10_6).drop 0) [0xc9] = true :=
  by decide +kernel

private theorem part1 : Tree.checks ((pack10_6.zip asks10_6).drop 1) [0xd236c1e451390000d032c1e451d33acb393500d1360000d136003a910000d136d43a91413dca35000000000000d7a1459d423e91cc3d0000003d00003d9d000000db9e45d995a1000095e0a19dcc3d913e4139ce2e310000d43a3dcf32c93100e14de252e451d33a3500000000d7a1459d4200000045000000d995a1450000a100d7a1459d423e91cc3d00009d00000000dd929545a1cc3d0000d7a145cc3d9d000000df96db9e45d995a1000045d995e0a19dcc3d913e41392d00000000c1c5e45139000000004ec1e451c5350000e45100004ee451c1c5ce2e3100000051e2e451c55200000051e2e451c552d33a350000c1e2e451e2e451c552392dd545e14d4a0000d43a3de4510000004de3e14dc14ed236e451390000c5e3e14de3e14dc14ed032e4513500004200000000d1369d42003a913d000000009142000000d89dd69542d43a913d46a1cd450000450000d136a1910000a1004500d136919d0000450000a100459d0000d1369d003acd45d6950000da96de9ed43ad89d46cd45d695a1913d41ca350000000000d89d954246a1cd450000a10045000000d9959d42000000d995d89d4246a1cd453e91cc3d0000000095cd459ea10000d8a1cd45469d00000000dd929546a1cc3dcd450000d846a1cd45cc3d9d0000950000df96de9e46cd45d995a100009500dca2d995d8a146cd459dcc3d913e4139ce2e3100000042910000910000919d410000000000d6954246a1cd459100009d000045d6950000de9ed89d46cd45d695a19141d43a3dcf32c93100e34ee252e14de451d33a3500000000e252e14de4519d954200000000e252e14de451d89d954246a1cd4500000000d89d4246a1cd45000000e252e14de451d9959d420000d9954200e252e14de45100e252e14de451d995d89d4246a1cd453e91cc3d00e34ee252e14de45141392d49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [511, 415, 415, 927, 927, 415, 927, 927, 927, 927, 927, 927, 415, 927, 927, 927, 415, 927, 927, 927, 511, 899, 935, 931, 931, 963, 963, 931, 903, 935, 931, 963, 963, 963, 963, 963, 963, 963, 963, 926, 926, 926, 926, 926, 926, 926, 927, 926, 926, 927, 927, 927, 926, 927, 926, 926, 990, 927, 926, 926, 926, 926, 927, 927, 926, 926, 927, 926, 927, 927, 927, 926, 910, 942, 910, 934, 911, 910, 910, 911, 910, 910, 966, 910, 910, 911, 966, 911, 910, 910, 910, 910, 910, 910, 910, 910, 942, 910, 934, 911, 911, 911, 910, 911, 508, 509, 504, 504, 504, 992, 992, 127, 255, 111, 111, 111, 111, 111, 111, 126, 127, 127, 126, 126, 127, 127, 126, 124, 127, 127, 618, 543, 543, 543, 543, 543, 671, 543, 607, 607, 671, 927, 607, 607, 543, 543, 543, 543, 671, 671, 543, 543, 607, 671, 543, 607, 607, 111, 611, 611, 542, 542, 606, 543, 543, 606, 606, 606, 606, 606, 543, 542, 606, 606, 607, 606, 614, 590, 590, 614, 591, 614, 620, 111, 632, 125, 618]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack10_6.zip asks10_6).drop 2) [0xcb3a350000cc4d4a0000ca2e31000091003d0000009d00009dc93d913e412d4939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479, 479, 479, 991, 479, 479, 991, 510, 510, 511, 255, 495, 495]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack10_6.zip asks10_6).drop 3) [0xc9] = true :=
  by decide +kernel

private theorem part4 : Tree.checks ((pack10_6.zip asks10_6).drop 4) [0xcdb5454a00000095410000cb322d0000a1000095000095a141310000a1000095000095a141cc3a350000a1000095000095a1410000a1000095000095a141ca2e31000091003d000091003da100003d000091003d950000003dce9d910000cf913ec93d95a1412d394549] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [927, 991, 927, 927, 959, 927, 927, 991, 927, 927, 927, 927, 991, 927, 927, 991, 958, 958, 958, 958, 958, 958, 958, 958, 958, 958, 958, 958, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 1003, 1003, 703, 703, 703, 639, 767, 767]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack10_6.zip asks10_6).drop 5) [0xcb3a35000091003d0000009d00009dca3d913e41392d5200c92d51] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [511, 991, 991, 991, 991, 991, 991, 991, 991, 1007, 1007, 511, 511]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack10_6.zip asks10_6).drop 6) [0xd0363900d13acc393500cb35000091003d0000009d00009dcd3d913e4139ce2e3100cf32ca310000c50051000000b90000b9c951c5524dd13a35000000000000d2a145429d3e91cd3d0000003d00003d9d000000004a45d395a10000009545d4a19dcd3d913e41392d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [927, 927, 927, 927, 735, 959, 991, 991, 991, 991, 991, 991, 927, 927, 991, 991, 991, 991, 495, 495, 495, 495, 511, 495, 495, 511, 1003, 990, 990, 990, 990, 991, 990, 990, 991, 1006, 1006, 1018, 1003]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack10_6.zip asks10_6).drop 7) [0x51c94dca49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 383]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack10_6.zip asks10_6).drop 8) [0xcb4d4a0000c92e310000ca3a350000000091003da14500000091003d000091003d413e9d392dcb4d49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [863, 863, 991, 863, 863, 991, 991, 863, 863, 991, 959, 959, 879, 879, 894, 894, 895, 895]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack10_6.zip asks10_6).drop 9) [0xca3a3500000000000000cbc1c9312ecc2d52b54e49cd4d4a0000000000a100000091003d009da145b5494ecd4d5139] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [959, 991, 991, 991, 959, 959, 959, 895, 895, 511, 1022, 511, 511, 895, 511, 895, 895, 1007, 1007]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack10_6.zip asks10_6).drop 10) [0xc93a3500ca4d00cc522dcb5139] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [511, 511, 1007, 1007]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack10_6.zip asks10_6).drop 11) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [959]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack10_6.zip asks10_6).drop 12) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [959]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack10_6.zip asks10_6).drop 13) [0xc9] = true :=
  by decide +kernel

private theorem part14 : Tree.checks ((pack10_6.zip asks10_6).drop 14) [0xcb2e310000cd3a35000000ce465241d04d392d00d2390000cc32c1d651cf4a3500c935d239cf4acb2e31d42d4500d5390000d1d04dc14ecc32d65135000000ce46ca45413dc935d539cb2e31d32d49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [910, 974, 974, 476, 477, 970, 718, 732, 223, 970, 543, 191, 607, 655, 655, 670, 670]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack10_6.zip asks10_6).drop 15) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [511]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack10_6.zip asks10_6).drop 16) [0xc9] = true :=
  by decide +kernel

private theorem part17 : Tree.checks ((pack10_6.zip asks10_6).drop 17) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [991]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack10_6.zip asks10_6).drop 18) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [991]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack10_6.zip asks10_6).drop 19) [0xca2e310000cc41460000cb3a350000b50049000000c10000c1c949b54a4d39452d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [735, 735, 735, 735, 767, 735, 735, 767, 975, 975, 991, 831, 990, 990]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack10_6.zip asks10_6).drop 20) [0xc9] = true :=
  by decide +kernel

private theorem part21 : Tree.checks ((pack10_6.zip asks10_6).drop 21) [0xce4d4a414500cf45ce4d492d00000000ce4d4a450000cc2ec92d45ce4d49413100000000ce4d4a450000ca31cf2d45ce4d4941cd3a35cb393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [1006, 879, 879, 639, 879, 975, 1006, 879, 879, 639, 879, 975, 879, 879, 639, 863, 879, 1003, 991]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack10_6.zip asks10_6).drop 22) [0xca3a35c9393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [1007, 1007, 991]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack10_6.zip asks10_6).drop 23) [0xca3a35c9393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [1007, 1007, 991]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack10_6.zip asks10_6).drop 24) [0xc9] = true :=
  by decide +kernel

private theorem part25 : Tree.checks ((pack10_6.zip asks10_6).drop 25) [0xca2e310000cb3a3500cd4ece5139cc4d2d464900c94945] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [959, 511, 1007, 1007, 1022, 1022, 959, 767]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack10_6.zip asks10_6).drop 26) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [991]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack10_6.zip asks10_6).drop 27) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [991]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack10_6.zip asks10_6).drop 28) [0xc9] = true :=
  by decide +kernel

private theorem part29 : Tree.checks ((pack10_6.zip asks10_6).drop 29) [0xcd3900cc4a3500cc4aca2e31cf2d4500d03900cb32d1513500c935d039ca2e31ce2d49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [1006, 1020, 1003, 766, 766, 1003, 703]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack10_6.zip asks10_6).drop 30) [0xc9] = true :=
  by decide +kernel

private theorem part31 : Tree.checks ((pack10_6.zip asks10_6).drop 31) [0xc9] = true :=
  by decide +kernel

theorem certified10_6 : Tree.Certified (pack10_6.zip asks10_6) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

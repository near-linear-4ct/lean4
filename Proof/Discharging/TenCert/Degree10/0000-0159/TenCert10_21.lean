import TenMask
import DFlat.Cartwheel.AllWords10
import NineAsksPack10_0
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack10_21.zip asks10_21).drop 0) [0xd2464e490000d0323545000000d246490000d7b54acd490000d4c1d74ab5cd494d454e510000d2464900000000357d7900000035de797d390000003a9100000049000000e5c2d6c1524ac951cd494e00e652cd49c9514d95e091cc41423d45cf322d000000000000d141d9b5464ac1520000d552c14d00000000000000419195000000350000df95413a913d0000003e7d00dad4c179e17de73dcb3536394ab5c92dc20000d8c2d4c1b5c92d4d514e000000000000000041919500000041df95913d0000003e7d00dbd3b579e17de73dcb353639b6ca2d52c10000d3b5d552c14d00000000000041919500000041df95913d0000003e7d00000000913e0000e2953e4179e17de73dcb353639b6c92dc200d8c2d4c14d514ed246490000490000ca2d5200d7b500ce2eca2de5c2ddc1524acd494e0000d552c100d7b500d5c1ce2eca2d524acd494d0000490000d4c1c92dc20000dcc2d4c1b6d7b5c92d4acd494e0000000000007dcb35954279360000000000e33a7936cb3595e091cc41423d0000000000e43e9542cc4179e17dcb3536e73d3900d8c2d4c1d74ab5c92dcd494d514531] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [767, 991, 479, 991, 1015, 503, 1015, 503, 1015, 991, 479, 503, 503, 479, 991, 503, 1015, 255, 511, 255, 767, 255, 255, 510, 511, 255, 767, 255, 511, 255, 511, 255, 255, 703, 927, 927, 927, 991, 991, 1015, 951, 951, 1015, 927, 927, 927, 927, 927, 927, 991, 511, 767, 447, 703, 1015, 951, 951, 1015, 927, 927, 927, 927, 927, 927, 991, 511, 703, 703, 767, 703, 447, 1015, 951, 951, 1015, 991, 927, 951, 951, 927, 927, 927, 927, 991, 447, 447, 767, 447, 703, 831, 703, 703, 703, 255, 767, 507, 763, 507, 763, 763, 763, 987, 987, 987, 991, 1011, 1011, 1011, 1011, 1011, 1011, 1015, 955, 955, 763, 507, 507, 507, 955, 955, 511, 1017, 1017, 955, 511, 955]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack10_21.zip asks10_21).drop 1) [0xcc322d00cb2ec92d314a4500ca4549] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [767, 1022, 1019, 1019, 767, 767]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack10_21.zip asks10_21).drop 2) [0xcc49460000cb322d0000ca2d5200c92d513145] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [511, 511, 511, 1019, 1019, 959, 895]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack10_21.zip asks10_21).drop 3) [0xcd41ce4946000000b50049000000c10000c1ca49b54a4dcc322d0000b50049000000c10000c1ca49b54a4dcb2ec92d3145] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [766, 766, 766, 766, 767, 766, 766, 767, 763, 763, 763, 763, 767, 763, 763, 767, 1018, 831, 831]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack10_21.zip asks10_21).drop 4) [0xcd490000ce4a45cd494d00cd490000ce4a45cd494d510000ce4a4d0000510000ccc141ce4a4d45cd49cb322d00005100ccc1ce4a4d0000ca2d5200c92d51000000ca2d5200c92d5141ccc1ce4a4d45cd4931] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 127, 255, 639, 383, 383, 511, 639, 383, 383, 635, 891, 379, 379, 891, 891, 379, 379, 383, 379, 379, 383]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack10_21.zip asks10_21).drop 5) [0xd0414d4a45000000cf41464d0000000091000000d27d7935393e00003500d49100007900d37935393a3d41d74d4549cc322d000000d14aa946000000cea94d00cea9cf4d414649000000cda94100cda9d0414d4a00000000910000d57d000000c14ed65179ca3536393e00d49100d8ca3536393d41d74dcb2ec92d494531] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [1014, 990, 510, 511, 511, 1015, 1015, 990, 990, 990, 894, 639, 639, 895, 639, 831, 831, 895, 831, 895, 639, 895, 1011, 1011, 1011, 987, 1011, 1015, 1011, 1015, 1011, 987, 987, 987, 891, 891, 831, 891, 891, 891, 639, 891, 1018]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack10_21.zip asks10_21).drop 6) [0xcb322d00000000cf41d0494aa9460000000000ca2d524eb5000000ca2dd4b552aa4d4a000000ca2d00d1c1cca9b5524e0000ca2dd3b652cdb54d4900000000c92d4eb500c92dd4b54d4a0000c92d00d2cec1c2cca9b54e00c92dd3b6cdb54d49514531] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [511, 767, 511, 511, 511, 511, 511, 511, 895, 511, 511, 767, 511, 511, 511, 511, 511, 767, 511, 511, 511, 511, 767, 895, 895, 959, 959, 1019, 1019]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack10_21.zip asks10_21).drop 7) [0xcc322d0000ca2d5200c92d510000cb2eca2d5200000000a90000000035003a913dcf394146000000009195420000cea900cd9141423dcf394549c92d514d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [991, 895, 991, 991, 991, 991, 991, 991, 1015, 1015, 991, 991, 895, 895, 895, 511, 511, 511, 511, 511, 511, 1019, 1019]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack10_21.zip asks10_21).drop 8) [0xca322dcb31494600c94945] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [959, 1019, 1019, 959, 959]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack10_21.zip asks10_21).drop 9) [0xcb2e3100cc32c9312d464900ca4945] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [959, 1019, 1022, 1019, 959, 767]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack10_21.zip asks10_21).drop 10) [0xd0c1524e4900cc494d000000009100009d410000a1004500009d000095000045d295a191413d4e4900cc494d510000cf4a4d0000d14e52cc4dc95149ce322d0000ca2d5200c92d510000ca2d5200c92d51cf4a4d0000ca2d520000a1004500009d00009d000095000045d295a1913d4100d0c1cd2eca2d524ecc4d00c92d000000000000d2913d429546a1cb450000910000919d0000450000a100459d000045d29500000035003ad39d46cb45d295a1913d414ecc4d514931] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [927, 951, 951, 959, 959, 959, 927, 927, 959, 927, 927, 991, 991, 991, 991, 927, 927, 959, 959, 959, 959, 511, 510, 447, 447, 447, 447, 479, 479, 479, 479, 447, 447, 959, 511, 511, 383, 383, 511, 383, 383, 511, 507, 507, 891, 891, 507, 955, 955, 955, 955, 987, 987, 955, 955, 959, 987, 987, 987, 991, 511, 383, 507, 1018, 507, 511, 383]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack10_21.zip asks10_21).drop 11) [0xcd4dcc454a000000a1004500009d00009d000095000045ce95a1913d41ca2e3100009100009d410000a1004500009d000095000045ce95a191413dcb32c9312d49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [955, 955, 955, 955, 987, 987, 955, 955, 959, 987, 987, 987, 991, 958, 958, 958, 958, 990, 990, 990, 990, 958, 958, 959, 1018, 639, 639]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack10_21.zip asks10_21).drop 12) [0xcc32ca313e4100cb413d522d00c92d51] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [511, 1007, 1019, 1007, 1007, 511, 511]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack10_21.zip asks10_21).drop 13) [0xcd2e3100cf422d45000000d046cb45cd2e3100ce32c931d046cb452d3e41000000cd2e310000b50049000000c10000c1cc49b54a4d2d45ca413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [751, 751, 751, 751, 767, 751, 751, 767, 1006, 1003, 879, 891, 894, 1018, 1007, 1007, 1006, 1003, 879]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack10_21.zip asks10_21).drop 14) [0xd04d46cf494100d04dcf494500cf4900d04dcf49ce454200cf49d04d00cf49d04d51000051cc45d04dcf49cd322d000000ca2d52460000c92d4651cc45d04dcf4931413e00d04d00d04d45cf49cb413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [879, 879, 383, 895, 383, 511, 895, 379, 379, 507, 507, 879, 879, 879, 879, 879, 975]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack10_21.zip asks10_21).drop 15) [0xd1cd45a94a460000000000c5c14e0000d3c54ed44d51cb3546cd4549413e00cc413dce2e310000000000d44d4649d04542000000d1a9d24d4acd454600000000d54ec552c951cf32ca31cd4546d44d49413e00004500d44d00d44d4549cc413d2d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [879, 879, 879, 879, 511, 507, 511, 895, 639, 639, 895, 879, 831, 879, 1007, 1007, 1006, 510, 510, 510, 510, 510, 511, 894, 766, 766, 895, 1006, 1007, 1018]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack10_21.zip asks10_21).drop 16) [0xcd322d000000ca2d0000cfc146cc454d4a5200000000d3a9c1cc45524e0000d0a9c1cc454d490000c92d000000d1b5c92dc246cc45494e000000c92dd2b546cc454a0000d4b6c92d46ceb5cc45494d5131413e00cb413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [1007, 511, 895, 511, 895, 767, 511, 767, 895, 511, 511, 767, 767, 767, 767, 511, 511, 767, 767, 511, 767, 511, 1019, 1019, 1007, 1007]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack10_21.zip asks10_21).drop 17) [0xd1494d0000d1494d51000000d0c951c14e5200000000d24aa946cc45c95152d1494dce322d0000cd2eca2d520000d1494ec92d510000cd2eca2d52000000d24aa946cc45c92d51d1494d313e4100cf42cb413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [943, 895, 383, 895, 511, 511, 511, 511, 511, 511, 895, 891, 895, 511, 763, 763, 511, 507, 507, 507, 507, 1007, 943]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack10_21.zip asks10_21).drop 18) [0xcb2e3100cc32c9312d3e4100ca413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [1007, 1019, 1022, 1019, 1007, 959]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack10_21.zip asks10_21).drop 19) [0x45000000cd9dce4d4ad34946d04541000000d2424ad34946d0450000d5522d00c92d510000d5522d00c92d51d14a460000cfc15200cb2ece4a3100ce4ad5522d00ce4a00cd9dce4a31c92d514d000000cc32354e00d4ca4d4e5100d4ca4d4e00d4ca4d4e513100d44ed552ca4dc9512dd34649d045413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [511, 447, 447, 447, 953, 953, 447, 319, 443, 447, 447, 506, 507, 447, 511, 447, 319, 383, 319, 943, 943, 943, 815, 943, 943, 943, 943]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack10_21.zip asks10_21).drop 20) [0x45000000d19d0000d485d19dce2e3100cf32ca31d485d19d2d3e4649000000ce2e3e310000d24a3e2dcc494541000000d085d6424649000000ce2e3100d24a2d42cc4945000000db464ace2e3100d19d00d34ddb464a2d00d24a00005100000051c1da4dc5d24ace2e3100004ddcc95152cf32ca31d24a2d4500d546cc45000051000000c5c100000000dd397d3a000000d77d363a0000d97ed085d77d363979cb35c1d8c551cd4d4ed546cc45ce2e310000de4e52cd4dc951cf32ca31d546cc452d49413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [443, 443, 950, 950, 950, 950, 951, 950, 951, 1015, 447, 446, 446, 447, 446, 447, 954, 251, 255, 254, 254, 254, 254, 254, 762, 575, 575, 702, 702, 762, 687, 942, 939, 943, 911, 943, 687, 687, 943, 942, 943, 939, 971, 974, 1002, 975, 943, 687, 943, 943]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack10_21.zip asks10_21).drop 21) [0xd64945410000d649450000004d0000000000cfc1314ab5c92dc200cfc14d514e00ceb5d246490000cc3235000000d1b54a0000cfc1d14ab54dd6494e5100000000d0c14a52c9510000d3c14ac9514d4ed649cb322d000000ca2d00d5c2d4c14a5200cd9d00cd9dd1b5d3c14a4d0000c92dcd9d00cd9dc92dd1b54ac200cd9d00cd9dcfc1d14ab5c92d4d514ed6493145413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [639, 383, 383, 383, 767, 639, 639, 767, 255, 255, 767, 763, 763, 763, 763, 255, 767, 763, 507, 507, 507, 511, 1017, 1017, 831, 703, 703, 955, 383, 383, 767, 703, 703, 767, 943, 943, 943, 943, 1007]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack10_21.zip asks10_21).drop 22) [0xc94549413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [767, 767, 1007, 1007]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack10_21.zip asks10_21).drop 23) [0xc92e310000ca49460000c500510000c10000c50051b94d452d413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [511, 511, 511, 767, 767, 511, 511, 511, 959, 895, 1022, 1019, 1007, 1007]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack10_21.zip asks10_21).drop 24) [0xcc322d0000000051d24d4aa9000000ca2d5200c92d5100d185ce9d4daa490000d64dce9da900d185ce9dd64d494531463e41000000cc322d00000000d39d4d4a4200d64d45000000d39d4200cd8500cd85d39d424daa0000d342cfa99dd64d4549314600d74d00d74d51000000510000d8aacfa900d54ec95145524946d74dcc322d000000ca2d5200c92d510000d4c14ed8aacfa90000cb2eca2d520000d0c1cfa94ec92d51454946d74d31413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 511, 511, 511, 703, 703, 511, 511, 511, 895, 507, 955, 511, 507, 507, 895, 507, 507, 943, 879, 975, 975, 879, 879, 959, 879, 879, 879, 831, 831, 1003, 1003, 959, 975, 879, 943, 975, 495, 495, 511, 959, 495, 495, 943, 943, 1003, 1003, 959, 1007, 1007]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack10_21.zip asks10_21).drop 25) [0xcb2e31000000d0cf45a94a46000000cc32ca319e00d2c951524d4600ce9ecd9dd14d45492d413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [895, 511, 1019, 895, 895, 767, 767, 895, 1022, 1019, 1007, 1007]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack10_21.zip asks10_21).drop 26) [0xcb322d00000000000000d1b5510000cec1514d4a9ea900d3a9000000cec1d3a9c29e51d44d494e460000000000d2c1b54a00ca2d00d2c1cda9b549524e000000d0a9c14ad4494d00000000c92d4ab500c92d00cf9ecc9db5494e0000cc9d00d1a9cec1b54ad4494d514531413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [767, 895, 767, 895, 511, 511, 767, 511, 511, 767, 767, 767, 767, 511, 767, 511, 767, 511, 511, 767, 767, 895, 767, 767, 767, 511, 767, 895, 895, 959, 767, 895, 1019, 1019, 1007, 1007]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack10_21.zip asks10_21).drop 27) [0xce85413e0000cd4a4d000000cc2ecb4d4e0000d146ca45cb4d4e51310000cf524ec951cb4d2d49d0413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 959, 511, 495, 511, 1003, 879, 879, 975, 1007, 1007]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack10_21.zip asks10_21).drop 28) [0xcd454a000000cf85413e490000ce4dcd454a0000cb2e3100cc32c9312d000000d09dd1a1ca4546cb2e31000000cc32c931479d00cc32c931d09dd1a1ca45462d41493d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [955, 955, 959, 959, 958, 958, 1018, 1003, 1006, 1003, 639, 639, 975, 1007, 1007, 751, 639]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack10_21.zip asks10_21).drop 29) [0xca4a3e4d410000ca4a4dcb4145c949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [895, 895, 895, 991, 895, 895]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack10_21.zip asks10_21).drop 30) [0xca2e3100000000cf4d4a4145000000d04d450000ce464d0000cb32c9319200cd92cc913dd04d45413e492d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [1007, 1019, 1007, 895, 895, 895, 895, 1007, 895, 767, 895, 895, 1022, 1019]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack10_21.zip asks10_21).drop 31) [0xcc322d000000000000d49d4691423d0000d1469d410000000000cf4a4691423d0000d09d910000ca2d5200c92d513d414d00000000d64691423d0000d646910000d64692cd913d41493e000000000000ca2d5200c92d510000ca2d5200c92d514dcb49913d420000d385ce9d910000d29ed585ce9d92cd913d413e4531] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [991, 1007, 991, 1007, 511, 511, 511, 511, 511, 511, 1007, 1007, 959, 1007, 959, 1007, 959, 1007, 959, 1007, 959, 1007, 511, 511, 511, 991, 959, 959, 959, 959, 959, 959, 895, 895, 895, 895, 959, 959, 959, 1007, 1019, 1019]) (by decide +kernel))

theorem certified10_21 : Tree.Certified (pack10_21.zip asks10_21) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

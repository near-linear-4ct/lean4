import TenMask
import DFlat.Cartwheel.AllWords10
import NineAsksPack10_0
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack10_13.zip asks10_13).drop 0) [0xc94945] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [959, 959]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack10_13.zip asks10_13).drop 1) [0xca3631000000000000cca94a0000cbc1cc4aa9452d524d0000c92d4d51cd494635] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [511, 511, 767, 959, 959, 895, 511, 511, 511, 959, 1015, 1015]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack10_13.zip asks10_13).drop 2) [0xc9] = true :=
  by decide +kernel

private theorem part3 : Tree.checks ((pack10_13.zip asks10_13).drop 3) [0xcc4d4a0000ca2e3100c93100cb52cc4dcd51352d49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [511, 1015, 1022, 1022, 895, 767]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack10_13.zip asks10_13).drop 4) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [991]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack10_13.zip asks10_13).drop 5) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [991]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack10_13.zip asks10_13).drop 6) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [511]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack10_13.zip asks10_13).drop 7) [0xc9] = true :=
  by decide +kernel

private theorem part8 : Tree.checks ((pack10_13.zip asks10_13).drop 8) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [1007]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack10_13.zip asks10_13).drop 9) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [1007]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack10_13.zip asks10_13).drop 10) [0xcc464100000000b50049000000c10000c1ca49b54a4d352d00cb2ec92d3145] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [1006, 751, 751, 751, 751, 767, 751, 751, 767, 999, 1006, 879, 863]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack10_13.zip asks10_13).drop 11) [0xc94900000051ca4d46c94941000051ca4dc94945] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [367, 367, 367, 367, 879, 847]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack10_13.zip asks10_13).drop 12) [0xcc2e3100000000cd4d4a46000000ca39cf4d35c93146494100cb41ce49452d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [879, 1007, 999, 879, 879, 639, 895, 975, 1006, 1006]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack10_13.zip asks10_13).drop 13) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [1007]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack10_13.zip asks10_13).drop 14) [0xcc3d42000000cd494d000000cd494e5200000000ce4aa946cb45cd49524d2d00c92d00c92dcd494d51350000ca2d5200c92d510000ca2d5200c92d51cd494d3141] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 511, 495, 495, 511, 495, 495, 895, 879, 895, 495, 495, 255, 511, 495, 495, 999, 1007, 927]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack10_13.zip asks10_13).drop 15) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [1007]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack10_13.zip asks10_13).drop 16) [0xc9] = true :=
  by decide +kernel

private theorem part17 : Tree.checks ((pack10_13.zip asks10_13).drop 17) [0xd1413d450000ca393d493500000000cc2e393d4100000000cd9d39423dd1414500000000cf42ce4146cb453d39cc2e49310000000000d0464a393d4100000000cd9d39423dd1414500000000c93146cb454100350000c931ca354100cf42ce4146cb453d39492d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [927, 951, 959, 1007, 999, 959, 1007, 1007, 927, 1007, 959, 959, 703, 703, 1007, 703, 703, 927, 958, 1006, 1007, 927, 1007, 959, 959, 766, 1007, 703, 703, 1007, 1007, 958, 1007, 766, 1014]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack10_13.zip asks10_13).drop 18) [0xca3631c93539] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [1015, 1015, 1007]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack10_13.zip asks10_13).drop 19) [0xca3631c93539] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [1015, 1015, 1007]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack10_13.zip asks10_13).drop 20) [0xc9] = true :=
  by decide +kernel

private theorem part21 : Tree.checks ((pack10_13.zip asks10_13).drop 21) [0xcc4d4a0000cb2e31000000c931ca353d392d49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [1015, 1007, 1007, 1022, 1022, 895, 767]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack10_13.zip asks10_13).drop 22) [0xc9] = true :=
  by decide +kernel

private theorem part23 : Tree.checks ((pack10_13.zip asks10_13).drop 23) [0xcb2e4500cb2e49310000cc4a450000ca454200c94541492d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [991, 991, 991, 767, 767, 1022, 1022, 767, 1022]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack10_13.zip asks10_13).drop 24) [0xc94541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [991, 991]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack10_13.zip asks10_13).drop 25) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [1007]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack10_13.zip asks10_13).drop 26) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [1007]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack10_13.zip asks10_13).drop 27) [0xca4d46c9494100ca4dc94945] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [895, 895, 895, 991]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack10_13.zip asks10_13).drop 28) [0xc9] = true :=
  by decide +kernel

private theorem part29 : Tree.checks ((pack10_13.zip asks10_13).drop 29) [0xc9] = true :=
  by decide +kernel

private theorem part30 : Tree.checks ((pack10_13.zip asks10_13).drop 30) [0xc9] = true :=
  by decide +kernel

private theorem part31 : Tree.checks ((pack10_13.zip asks10_13).drop 31) [0xc9] = true :=
  by decide +kernel

theorem certified10_13 : Tree.Certified (pack10_13.zip asks10_13) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

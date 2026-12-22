import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_3
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_109.zip asks9_109).drop 0) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_109.zip asks9_109).drop 1) [0xcd35893a4600000000000065002d4a2900000065002d2945000000ceccad42a1c929ae0000ca2aa1c929ccad454935463900cba1d13e00000000000065002d4a46d045290000ca2ac9294649cba135d13e3941cf3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [413, 127, 411, 411, 443, 63, 127, 413, 471, 415, 349, 63, 159, 159, 383, 347, 347, 379, 349, 347, 347, 379, 127, 349, 471, 383, 479, 415, 479, 383]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_109.zip asks9_109).drop 2) [0x2d2a000065002d294235393d000000cd353e3900000065cb2d2a00000000cc353a000045ce4ac949392e65ca2d293d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [251, 251, 471, 463, 507, 507, 506, 507, 508, 351, 351, 351, 379, 379, 507, 379, 382, 381, 383, 351, 351, 383]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_109.zip asks9_109).drop 3) [0x65002d4a2900c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 507, 507, 507, 255, 255]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_109.zip asks9_109).drop 4) [0x65ca2d2a000000000000cc35413e39000000cb353a4100000000ad45350000a10000ad0000ada14541393d2e65c92d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [379, 379, 379, 379, 379, 379, 379, 379, 379, 471, 471, 463, 475, 471, 475, 415, 475, 507, 507, 506, 507, 508]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_109.zip asks9_109).drop 5) [0xd53a89d039d23d3e46410000000065002d2a3e00000000d14a2a96d489d0393ecf3d41450000cb2a3e00cc95000000d53a89d039cb2a3ed23d464100000000d5893a42d0393ecf3dcb2a00d039000000ce8a3a96d489d039cb2a3ecf3d4145490000490000000000d5893a42d0393ecf3dc9494a45000000d53a89d03900d489d039453ed23d4100000000d039d33d3e4ac9490000000000d5893a42d0393ecf3dc9494a45000000d53a89d0390000cd4ac94996d489d039453ed23d412e65ca2d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [235, 463, 427, 427, 411, 427, 399, 411, 415, 251, 187, 447, 255, 507, 491, 443, 443, 443, 443, 443, 443, 443, 251, 251, 251, 429, 429, 463, 415, 175, 159, 159, 191, 175, 175, 191, 127, 253, 447, 237, 237, 463, 413, 249, 249, 251, 253, 191, 175, 175, 191, 253, 253]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_109.zip asks9_109).drop 6) [0x65cb2d2a00000000000000d1893a0000cc89cd458a39ce3d95423e0000000000cf3596893a000000d5b14ac9498a00d4c9494a45393e0000d03a8900d34ac94939d2453d412e65ca2d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 491, 431, 251, 251, 255, 447, 499, 479, 491, 491, 415, 443, 447, 431, 415, 379, 379, 447, 507, 507, 506, 507, 508]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_109.zip asks9_109).drop 7) [0x6500000000cea14145002a652d46000000000000dc893a00000000cfad35d095ae8a3900d889000000cfad35d796aecd95393d3ea14100000000d5953edd3d42a100000000d4893a9500cfad00d6a2cea195393edb3d414546cb2a49000000000000d235d33d3e893a000000000000000000c949ae424a8a0000c94942459535000000d1ad954ac9490000d9ad95c9494541463e0000cc8900de95c9494542000000cc89daa14ac94946db45413d392e65ca2d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [443, 251, 379, 379, 443, 443, 379, 379, 379, 379, 127, 379, 319, 379, 383, 319, 255, 447, 475, 471, 383, 415, 471, 479, 491, 491, 507, 507, 253, 381, 493, 463, 477, 415, 351, 447, 381, 253, 381, 471, 383, 431, 381, 471, 383, 447, 431, 415, 447, 253, 253, 255, 505, 253, 253, 253, 507, 505, 507, 255]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_109.zip asks9_109).drop 8) [0xc9414549000065002d293539] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 507, 255, 255, 509, 479, 479]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_109.zip asks9_109).drop 9) [0xc92a49000065002d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 507, 509, 509]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_109.zip asks9_109).drop 10) [0xc92a49000065002d294541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 507, 509, 509, 447, 447]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_109.zip asks9_109).drop 11) [0xc92a414549000065002d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 507, 509, 255, 255, 509]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_109.zip asks9_109).drop 12) [0xc941000049ca45c9413dcb39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [175, 175, 431]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_109.zip asks9_109).drop 13) [0x2d2a0000cd9542290000002d2a00000065002d3a29cf45413d0000002d2a000000ce3e454229000000002d2a000065002d293ecf45410000d34542000000d1cf4546d0492d65410000cb4965cc2d2a000065002d000065002dcd95d34542000045d24a0000cf45d24a2e65ca2dc94941293d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [251, 507, 251, 251, 315, 315, 379, 315, 315, 379, 504, 506, 253, 504, 504, 444, 317, 427, 427, 443, 427, 430, 429, 431, 431, 431, 319, 427, 430, 429, 427, 427, 443, 431, 427, 430, 429, 303, 319, 427, 430, 429, 431]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_109.zip asks9_109).drop 14) [0xce3a3d0000cb2a49000065002d29000000d1a14641cd45000000d1a14146cd45cb2a4900000000000000d2cc9596c949464aa1cd45420000d04ac94946cf45412e65ca2d293d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [251, 379, 383, 379, 255, 443, 443, 507, 507, 253, 253, 255, 253, 255, 253, 491, 491, 507, 493, 493, 495, 495]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_109.zip asks9_109).drop 15) [0x4641c9453d3a000000ca414549000065002d29cb3d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [491, 491, 507, 239, 239, 493, 431, 367, 431, 495, 495]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_109.zip asks9_109).drop 16) [0x2d2a000065002d293d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 507, 507, 510, 509, 495, 495]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_109.zip asks9_109).drop 17) [0xc92a49000065002d293a] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 507, 509, 509, 495]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_109.zip asks9_109).drop 18) [0xcf39cd3d4145000000ca2a464100ca2a00cf39cd3dca2a414549000000004900000000cc42893e39cd3d4500000000d096cb9589393ece3d00cf39cd3d45412e65c92d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [491, 475, 431, 431, 447, 443, 431, 447, 431, 251, 251, 507, 507, 493, 253, 253, 255, 255, 493, 253, 253]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_109.zip asks9_109).drop 19) [0x2d2a000065002d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 507, 507, 510, 509]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_109.zip asks9_109).drop 20) [0xc92a49000065002d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 507, 509, 509]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_109.zip asks9_109).drop 21) [0xca414500ca4100cb3dca41454900000000cc393dca412e65c92d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 443, 507, 507, 191, 255, 253, 253]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_109.zip asks9_109).drop 22) [0x2d2a0000000081393d000065002d4129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 507, 495, 495, 447, 447, 507, 510, 509]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_109.zip asks9_109).drop 23) [0x4500000000cbad42a1c929ae00cbad4549463900cd3e00caa1cd3e3941cc3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [415, 479, 351, 351, 191, 191, 383, 351, 351, 383, 479]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_109.zip asks9_109).drop 24) [0x2d2a000065002d293d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 507, 507, 510, 509, 383, 383]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_109.zip asks9_109).drop 25) [0x2d2a000065002d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 507, 507, 510, 509]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_109.zip asks9_109).drop 26) [0xcf89cd393ecc3d414500000000cb2a3ece3d464100cb2a0000cf89cd39cb2a3ecc3d41454900000000490000000000d0893a42cd393ecc3dc9494a45000000d03a89cd3900cf89cd39453ece3d412e65ca2d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [491, 431, 431, 415, 431, 415, 415, 447, 255, 251, 251, 507, 507, 493, 415, 253, 253, 447, 255, 255, 493, 415, 253, 253]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_109.zip asks9_109).drop 27) [0x2d2a000065002d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 507, 507, 510, 509]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_109.zip asks9_109).drop 28) [0xc92a49000065002d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 507, 509, 509]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_109.zip asks9_109).drop 29) [0xca45c9413dcb39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 431]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_109.zip asks9_109).drop 30) [0xcd45413d0000cd454100000065cb2d2a0000cc95cf45420000000045ce4a2e65ca2dc94941293d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [251, 255, 507, 507, 319, 319, 506, 507, 508, 431, 431, 431, 431, 495]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_109.zip asks9_109).drop 31) [0xc92a49000065002d293d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 507, 509, 509, 495, 495]) (by decide +kernel))

theorem certified9_109 : Tree.Certified (pack9_109.zip asks9_109) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_1
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_62.zip asks9_62).drop 0) [0xca2a2d000000cc4a46b1cb45c949293d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 510, 507, 383, 383]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_62.zip asks9_62).drop 1) [0xc92a2d0000a10000ad0000ada14529413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 383, 383, 383, 383, 383, 510, 507, 479, 479]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_62.zip asks9_62).drop 2) [0xce4a29953d0000ca2a2d0000cc42cd3d4a294500c9290000cc42cd3d2dc92945493ecb41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 251, 255, 415, 255, 255, 251, 255, 255, 127, 191, 447]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_62.zip asks9_62).drop 3) [0xca2a2d00000000cd45cb3d95423e0000ce4acc45c9493e4129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 479, 447, 383, 383, 447, 510, 507]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_62.zip asks9_62).drop 4) [0x49ce4542953d0000cda100cda14946cc45412d0000000000cba146ce4542953d0000000000ca39894ac9493dcda146cc4541293e] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 447, 255, 447, 383, 447, 383, 447, 479, 479, 255, 255, 255, 255, 255, 447, 479, 479, 507, 479]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_62.zip asks9_62).drop 5) [0xc9] = true :=
  by decide +kernel

private theorem part6 : Tree.checks ((pack9_62.zip asks9_62).drop 6) [0xca45420000c92a2d00cc4aca45cb492941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 510, 507, 447, 383]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_62.zip asks9_62).drop 7) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_62.zip asks9_62).drop 8) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_62.zip asks9_62).drop 9) [0x49ca45c941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 191]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_62.zip asks9_62).drop 10) [0xcc45423d00ca2a412d00000000cc4542393d000000cd4ac949393dcb454129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 447, 447, 447, 383, 447, 447, 510, 447, 383, 447, 507]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_62.zip asks9_62).drop 11) [0xc9] = true :=
  by decide +kernel

private theorem part12 : Tree.checks ((pack9_62.zip asks9_62).drop 12) [0xca2a2d00cd46cb45cc49293e4100c9413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 255, 510, 507, 479, 383]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_62.zip asks9_62).drop 13) [0xca45c941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_62.zip asks9_62).drop 14) [0xc9] = true :=
  by decide +kernel

private theorem part15 : Tree.checks ((pack9_62.zip asks9_62).drop 15) [0xc9] = true :=
  by decide +kernel

private theorem part16 : Tree.checks ((pack9_62.zip asks9_62).drop 16) [0xc9] = true :=
  by decide +kernel

private theorem part17 : Tree.checks ((pack9_62.zip asks9_62).drop 17) [0xc9] = true :=
  by decide +kernel

private theorem part18 : Tree.checks ((pack9_62.zip asks9_62).drop 18) [0xc9] = true :=
  by decide +kernel

private theorem part19 : Tree.checks ((pack9_62.zip asks9_62).drop 19) [0xdb2e290000cb6532c9292d00000000cd6542a100d449d52e2a3200ca2a00000000004546b1add44900000000dd45ad4600de450000dd4546adb14ad4490000ce4546000000b1df46adce454ad44942a1ca2a322d000000d34ab1d44900000000dd45ad46d3b14ad4490000ce45460000d6dd45ad46d3b14ad44942a132db2ec92d2935d7310000db2e2900c9292d00d73100d731db2e2900ca2ad731c9292d89dc36d1353acf39d03d0000dc363acca1da29d82dd731d23ed935cf39d03d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [282, 266, 346, 347, 346, 267, 283, 267, 91, 95, 91, 95, 27, 31, 95, 27, 27, 27, 347, 94, 95, 94, 94, 95, 30, 31, 31, 30, 31, 95, 30, 30, 30, 31, 30, 30, 346, 344, 344, 282, 282, 346, 323, 331, 331, 330]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_62.zip asks9_62).drop 20) [0xd136cb353ac939ca3d00d029ce2dcd31cc3ecf35c939ca3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [346, 351, 351]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_62.zip asks9_62).drop 21) [0xcb353ac939ca3d00d029ce2dcd31cc3ecf35c939ca3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [347, 351, 351]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_62.zip asks9_62).drop 22) [0xd82e290000ca2ac929322d35d7310000d82e2900c9292d000000cd652e32000000000000d0a6a142450000db4546000000addb4546a1a58932d82e2900c92900ca2ac92900000000d0a6a142450000db4546000000addb4546a1a5ca2ac92989322d35d731d6413e0000d82e2900d7312d0000d82e2900d7312dce3e89d936d4353ad33dd2390000d43a35d23900d33d00d33dd43a35d239ad0000d6413ed33d0000d6413ed33dd43a35d2392d000000d6413e2d0000cb652dd93a36d33dd2390000d6413ed43ad239d33d000000cd6589d6413ed43ad239d33dad0000000000cc45a546000046cc45a14200dc4600dc46a1cc4541ad0000000000004546a1a58900000000cc45a546000046cc45a1420000cc45460000dccc45a54600cc45cfa5a14289add6413ed33dd43ad2392d3532d731da2ad5294ad149] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [95, 95, 95, 95, 351, 31, 95, 31, 95, 95, 31, 94, 94, 95, 94, 94, 158, 31, 95, 31, 95, 31, 95, 95, 31, 158, 217, 155, 155, 218, 155, 195, 203, 219, 219, 219, 219, 219, 211, 155, 219, 211, 218, 242, 155, 219, 155, 139, 155, 139, 94, 94, 95, 94, 95, 94, 95, 95, 95, 158, 219, 91, 91, 95, 91, 95, 91, 95, 95, 95, 155, 219, 220, 217, 219, 203, 219, 203, 158, 155, 155, 158, 143]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_62.zip asks9_62).drop 23) [0xd02e6532000000cf366532e02e290000cc2acd6532ca292d0000000000d032652e2a89000000b100490000dcb14ac9494589e02e290000cd6589cc2aca292de1363a00000000cb492acf653236000000e13acf653236e02e2900cc2a00cd6500e13acc2acd653632ca292dda41000000cb492a0000cb2a49d02e653200000000a10000ad45360000a10000ad45cf366532e02e2900cc2a000000a10000ad4536cc2acd6532ca292dda41d13a893ed83d0000000000b10000a54565cb492e2a0000db49b10000db49b1000000a500db49b141a145ce650000b10000a545cb49de2e2a320000db49b10000db49b1000000a500db49b141a145cc2a00000000d2a14146a5000000dd4146a54900000000a1414a000000d2a141a546db49b1000000494100000000ad41a5db49b10000db49b1000000a500dbb14942ad0000d3a6addd49d2a500d3a6d2a5db49b141a145cc2a322d0000b100490000dcb14ac9494500000000d2a14146a500dc4ab1c9490000a500000000d5b2ad41a10000d2a141a5dcb14ac9494532e02eca2d2900000000460000ad45cb492e2a0000a10000ad4500cb49000046000000a5ad45cb492e2a8900000046a10000a10000a1ad450000460000ad45cb49de2e2a00000000dbb149ad46000049000000dbb149ad46a10000db49b10000db49b1a10000dbb149000000dbb149d4a542a1ad45000046000000a5ad45cb49de2e2a89320000a10000ad4500000046a10000a10000a1ad4589cc2a00000000dbb149ad46000049000000dbb149ad46a10000db49b10000db49b1a10000dbb149000000a500dbb14942a1ad450000490000dbb1490000b100dbb149ad460000b100dbb1490000dbb1490000b100dbb149ad46a10000db49b1000000a5db49b1a10000b100dbb1490000a500dbb1490000b100dbb149d4a542a1ad4589cc2a322d0000dc4ab1c9490000b100490000dc4ab1c94946a10000dc4ab1c9490000dc4a00dc4aa5c949b1a10000dc4ab1c949000000a5dcb14ac949a1ad4500000000e02eca2dada54600dc4ab1c9490000dc4ab1c949000000d642a5ad00dc4ab1c94946a10000dc4ab1c9490000a500dc4a00dc4aa5c949b1a10000e02eca2da500dc4ab1c949000000a5dcb14ac9490000a500d5b2d4a5dcb14ac94942a1ad458929da413ed83dd93a35df31d739] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [95, 95, 95, 95, 95, 95, 95, 91, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 91, 95, 95, 95, 31, 31, 31, 95, 31, 95, 95, 31, 95, 95, 95, 31, 31, 31, 95, 95, 31, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 94, 94, 94, 95, 95, 95, 94, 95, 94, 94, 94, 95, 95, 94, 94, 30, 30, 30, 286, 31, 30, 30, 31, 31, 95, 31, 30, 286, 30, 30, 31, 30, 286, 286, 346, 346, 346, 346, 346, 346, 346, 282, 282, 282, 283, 88, 89, 88, 88, 88, 91, 90, 346, 91, 90, 90, 91, 91, 95, 91, 90, 346, 90, 90, 91, 90, 346, 346, 280, 25, 25, 25, 282, 282, 282, 282, 282, 282, 282, 90, 91, 90, 90, 90, 472, 346, 346, 346, 347, 282, 27, 27, 27, 410, 410, 27, 27, 155, 31, 31, 95, 155, 155, 155, 27, 27, 155, 155, 155, 219, 155, 155, 219, 158, 158, 31, 30, 30, 30, 286, 30, 31, 30, 30, 30, 31, 30, 30, 30, 30, 30, 158, 30, 31, 30, 159, 30, 158, 158, 30, 30, 158, 158, 154, 154, 154, 282, 155, 154, 154, 154, 152, 152, 152, 153, 152, 152, 152, 280, 153, 152, 152, 152, 154, 154, 154, 155, 408, 410, 410, 322, 322, 322, 323, 450, 450, 331, 331, 331, 347, 323, 323, 323, 331, 451, 451, 456, 456, 448, 449, 450, 386, 387, 386, 387, 387, 395, 384, 385, 386, 394, 402, 394, 155, 219, 155, 155, 219, 395, 402, 402, 410, 410, 394, 386, 387, 395, 387, 395, 394, 386, 387]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_62.zip asks9_62).drop 24) [0xa1cc413eca3d0000cc413eca3dcb3a35cd31c939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 223, 95, 351, 159]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_62.zip asks9_62).drop 25) [0xa1cc413eca3d0000cc413eca3dcb3a35cd31c939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479, 351, 351, 415]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_62.zip asks9_62).drop 26) [0xd02e2900c9292dcc3d00cc3dcd3a35cf31cb39000000d13a36cb3900cd3acb3900cc3dcd3acb392d3532cf31d22ace294aca49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 219, 207, 251, 251, 223, 219, 251, 219]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_62.zip asks9_62).drop 27) [0xcf363a00cd4100cd41c93a893ecb3d0000cd413ecb3dcc3a35ce31ca39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [351, 415, 351, 287, 415, 415]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_62.zip asks9_62).drop 28) [0xca3d00cb3a35cc31c939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 223]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_62.zip asks9_62).drop 29) [0xca3d00cb3a35cc31c939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_62.zip asks9_62).drop 30) [0xcb3d00cc3a35ce31ca3900000000cc3aca392d3532ce31cf2acd294ac949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 251, 251, 251, 223, 223]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_62.zip asks9_62).drop 31) [0xca3a893ecc3d00000000c92a322d0000b10049293ecc3dcd3a35ce31cb39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 223, 223, 478, 475, 478, 479, 463, 399, 415]) (by decide +kernel))

theorem certified9_62 : Tree.Certified (pack9_62.zip asks9_62) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

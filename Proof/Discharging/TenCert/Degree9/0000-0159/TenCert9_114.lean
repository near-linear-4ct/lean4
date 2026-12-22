import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_3
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_114.zip asks9_114).drop 0) [0x4900d142d03545cd410000000000cc7d363a00cb9500ca7dcb953a354a2900c929cf3549ce45cd413dd239] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [175, 31, 31, 167, 175, 175, 191, 189, 431, 175, 175]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_114.zip asks9_114).drop 1) [0xd045954235000000d1953ed64542000000ca492a0000d195cb7d31293e00cb7d00cb7dd1953ed645423539000000cf7d3acd954200cd950000ca492a00d331290000d94900dcc9494a2945cb7dcd95423a35000000004ad645adca492ad82900000000adb1ca492ad829cd95d64542393d00000000d3313a35d4453d00000000cb7dce95313e35d4450000d231cc7d3600d549d74635d4453d390000d7463900d7460000b1d746393dd445ca492a00000000dab14ac9493135d44500cc7d0000ce95cc7d363e000000dab14ac94931cb7d0000d746dab14ac94900d74600d746dab14ac949313e35d4453900cd950000cd95cf7d363a0000db4ac94931cd9500d746db4ac9493a35d445d8393d2941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 159, 399, 391, 423, 399, 191, 255, 191, 175, 159, 191, 399, 391, 423, 399, 175, 191, 431, 431, 253, 255, 189, 189, 429, 252, 484, 484, 412, 428, 444, 428, 428, 428, 428, 428, 61, 127, 127, 316, 61, 127, 63, 316, 63, 31, 287, 303, 317, 317, 271, 271, 303, 303, 287, 415, 287, 303, 317, 317, 319, 303, 431, 303, 431, 287, 319, 431]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_114.zip asks9_114).drop 2) [0xca2ac92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 255]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_114.zip asks9_114).drop 3) [0xd645410000cc7d36000000d7a142450000d9a146d64541353900d53a00cd95d53a3500000000000000cd95d2ad2a4a9646a14200000000dda22a4ad9a14641d445393d000000d7a145420000d84a46d64541000000d0953ecc7d36000000000000cb7dd095a1463e4a00d7a10000cb7dd0954ad7a13e45420000d9a1d84a46d64541353900cd95d53a000000dc9645420000d84a46d64541cd95d53a3500004500000000cd9546a196000000cc7d36da35960000cd959600cfaddccd95dccd95d131cc7d36da359646a14ad4454200d84a00cd95d9a1d84a46d64541393d29000000d7a145420000d9a146d6454100cd95d53a000000d7a1450000d9a146d6454142cd95d53a353d000000d0953ecc7d36000000000000ceadd095ae3ec92942a14600000000ca2aae3ec929d9a14641000000dba23ec929d7a142d6414535000000c929964200c9294100c9290000c929ae0000cc7d3600d3aecead35ca2ac92942a100dda2ca2ad9a1c9294146d4453d3949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [253, 125, 245, 231, 63, 383, 191, 127, 127, 383, 383, 191, 191, 319, 189, 127, 191, 127, 63, 127, 191, 319, 191, 127, 455, 455, 487, 399, 127, 399, 399, 415, 463, 431, 127, 431, 431, 447, 127, 255, 383, 127, 383, 183, 175, 127, 127, 255, 255, 383, 319, 319, 95, 127, 351, 399, 319, 463, 127, 127, 287, 191, 319, 287, 191, 127, 319, 127, 319, 455, 455, 487, 63, 127, 431, 431, 447, 253, 253, 253, 127, 125, 253, 253, 127, 127, 191, 127, 461, 493, 189, 127, 189, 319, 189, 485, 487, 429, 429]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_114.zip asks9_114).drop 4) [0xcf953e0000cb7dcf3e95413539000000d0313a350000ca492a0000cc7d36000000000000d3aed2adb14ac949a24500000000d145ad460000d2ad46d145b14ac949a19600ce96cd95413529393d42] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 255, 255, 255, 255, 255, 255, 255, 255, 255, 447, 447, 383, 503, 495, 509, 509, 495, 495, 495, 479, 383, 383, 383, 495, 495, 383]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_114.zip asks9_114).drop 5) [0xca7d36cb354a2900c92949393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 503, 495, 255, 255, 447, 447]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_114.zip asks9_114).drop 6) [0xc9492a0000ca7d3600000000b10049a1410000a10000a141a53529393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 383, 383, 383, 255, 255, 255, 383, 383, 503, 495, 509, 509, 447, 447]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_114.zip asks9_114).drop 7) [0xca367d3a00000000cb41464ad04529ce49000000000041464ad04529ce49c97d0000004641000000464100009900d399d446414a29ce49cc453d3a350000cd41460000cd4146d24a29cf49d14539] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 253, 127, 191, 191, 191, 191, 255, 255, 189, 127, 191, 399, 207, 95, 223, 461, 207, 95, 223, 461, 487, 455, 463]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_114.zip asks9_114).drop 8) [0xcb2dca492a000000d0367d3a0000cc7d00cf31cc7d3d3a350000cd7d360000ce31d445cd7d363d0000004900000095d63d3ed1adc949b14a000000490046990000000000d346b14ac9493195d2993e00d64ac949d5463d41d445353929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 191, 255, 431, 447, 447, 191, 191, 447, 191, 447, 447, 255, 255, 255, 487, 487, 487, 495, 463, 463, 463, 495, 463, 495, 508, 508]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_114.zip asks9_114).drop 9) [0xdbad4a3d4200dd3d45000000d8cda1a24aad0000d2a2cda1ad45dc3d414600000000d3ad3a4a46000000cf4aad3a45000000cda1a2000000d9a2cda1ae3ad3ad4a000000d1893ecda13a00d2a2cf4acda1ad4546410000df4a46dd45dc413d2900000000d7a1ceadae00d6aecead450000000000da7d363e0000d4367d390000cda100cda1d1893e7e0000d07e3ecb7d3935a2ca2ac929ae000039de35000039de35d1893ecda145413a000000cc8900cc89d5a142c929aedd453adc413d4649] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 191, 383, 479, 431, 431, 415, 415, 477, 477, 445, 445, 479, 487, 471, 471, 463, 463, 255, 383, 383, 319, 383, 479, 127, 127, 383, 255, 319, 319, 479, 127, 383, 479, 127, 255, 383, 127, 383, 479, 383, 479, 383, 383, 253, 381, 255, 381, 381, 381, 381, 127, 381, 127, 255]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_114.zip asks9_114).drop 10) [0xc9492a000000cb7d360000ca7d36393acc35293d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 503, 503, 495, 509, 509, 383, 383]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_114.zip asks9_114).drop 11) [0xc9492a0000000000cd7d360000ca7dcb417e35cc39893e3a00000000a1410000ad0000b10049a5453a3d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 383, 383, 383, 383, 383, 479, 479, 479, 479, 479, 447, 447, 479, 509, 509]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_114.zip asks9_114).drop 12) [0xce7d36d7358939d83d3e4641000000de89393ed63d00003900dc89da393ed63d414500000000000000ce7d36d7358939d83d3e4641000000de89393ed63d00003900dc89da393ed63d414500000000ce7d00d3953589393edb3d0000390000000000d27d36420000cb7d7e00d5cb7dcf957e4235893a000000d0367d42d935de89393ed63d4500000000dd96d73589393ed83dcd95d446d145414a29000000cc89393d00cd950000000000ce7d36d7358939d83d3eca2a4641000000de89393ed63dca2a0000d7353ada3900d735dc89da393ed63d4145c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 415, 479, 189, 189, 191, 245, 231, 189, 189, 191, 127, 191, 191, 191, 223, 63, 63, 191, 431, 399, 415, 415, 415, 479, 399, 431, 415, 431, 415, 415, 415, 63, 159, 191, 191, 447, 175, 159, 159, 191, 191, 191, 247, 239, 191, 191, 191, 255, 255, 429, 413, 413, 189, 189, 191, 245, 231, 189, 189, 191, 253, 253]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_114.zip asks9_114).drop 13) [0xcb2dca492a000000cd89393d000000000000cc7d89353e390000d545890000cc357d393d3a000000d48939d0453ed13d954200003900000000d37d360000d696ce9531d945353a89000000d27d3645000000ce9596cf7d36890000000000d746b14ac949318a00d6ce9596cc7d89d94535393e00000000ce958900d845d3897d36000000da4ac949318a0000da4ac9497ece9589d845353a00da4ac949d845393d4129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 479, 255, 431, 431, 431, 471, 487, 487, 463, 479, 255, 191, 255, 431, 447, 471, 479, 487, 487, 495, 431, 415, 431, 487, 495, 463, 431, 415, 415, 447, 447, 447, 351, 351, 319, 319, 351, 319, 351, 447, 319, 479, 319, 319, 319, 508, 508]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_114.zip asks9_114).drop 14) [0xd4ade13d2a4aa141000000dda13d420000d795addc3d4145460000000000cd953da141000000000000cb357d39d395a1423d00000000d28995393e00000000d07d3600dba2358a39000000d17d3600d596cd95353acc39893dd8a1414a460000000000d289953e390000dda10000cb357d393ade953d42000000000000cea13e897e35000000cb7d3e35393a000000d2893a00d97ddf35393ed7ad95dc3d414529000000000000da89393e0000d6893ae0393da141000000cfaddd3da1420000000000cea135893a0000d9957d00cb7ddf9535393edc3d414546ca2ac92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [477, 477, 471, 445, 493, 431, 479, 445, 381, 253, 319, 445, 463, 445, 445, 447, 253, 253, 255, 351, 319, 479, 319, 351, 319, 351, 319, 319, 319, 479, 351, 479, 351, 351, 319, 479, 319, 383, 447, 319, 383, 319, 439, 431, 415, 191, 439, 431, 447, 447, 447, 319, 447, 447, 351, 351, 319, 191, 383, 319, 127, 127, 255, 255, 127, 381, 381, 253, 381, 383, 381, 253, 253, 253, 253, 255]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_114.zip asks9_114).drop 15) [0xc9354541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 447, 447]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_114.zip asks9_114).drop 16) [0x4900caadce4245cb41000000cd394a2900c92949cc45cb413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 191, 255, 191, 319, 191, 191]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_114.zip asks9_114).drop 17) [0xcd3e9542000000cb9545420000cb95d14542393d0000ce4500cf46ce453dca492a000000cc95393ece4500d24ac94900d04ac94939ce453d2941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 415, 447, 447, 255, 445, 508, 319, 319, 319, 447, 447, 447, 319, 447]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_114.zip asks9_114).drop 18) [0xcda14542cc41953e000000000000d2cb95963946a14a000000ce394ad0a19645420000d14a46cf45413d290000000000cda14542cc41953e00ca2ac9293d49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 447, 447, 447, 479, 479, 255, 255, 447, 255, 383, 383, 447, 255, 255, 255, 383, 447, 447, 447, 479, 479, 509]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_114.zip asks9_114).drop 19) [0xcb41464a00000000009599420000ce423ecd4139cc3d4a452900c9290000ca2a41c9294549] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 255, 255, 447, 447, 447, 447, 447, 447, 255, 255, 255, 255, 509]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_114.zip asks9_114).drop 20) [0xce3e41cb3d390000ce3e41cb3d00000000caad4a29cc45cf494600cd29cf49c9a1ce3e41cb3d3935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [413, 351, 127, 349, 383, 471, 471, 471, 471, 471]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_114.zip asks9_114).drop 21) [0xc9492ace294235393d000000cc3e393500000000c9492acd29363900cb3aca39353d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [471, 501, 501, 503, 503, 351, 351, 351, 381, 381, 383, 351, 351, 383]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_114.zip asks9_114).drop 22) [0xca413ecb3d4a2900c929493935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 479, 447, 255, 255, 503, 503]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_114.zip asks9_114).drop 23) [0xca492a0000a10000ad0000ada1452936413d39000000ce3a413d0000cb2dca492a0000cc89cf413e00000000cd41a54ab1c9490000490000b10049ad00000000adcd414ab1c949a5453d293935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 127, 255, 255, 127, 127, 255, 127, 127, 127, 255, 255, 255, 415, 415, 508, 508, 471, 471, 471, 375, 375, 375, 375, 375, 375, 501, 501, 503, 471, 471, 503]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_114.zip asks9_114).drop 24) [0xca95964100d0413d3ece390000cf41450000003d00000000cb95cc89423a3ecd3d454acf412900003d00000000cc89423a3ecd3dc92945cf4149ce3935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [183, 159, 159, 415, 183, 183, 407, 407, 407, 415, 183, 183, 247, 245, 245, 471, 471, 479, 471, 479]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_114.zip asks9_114).drop 25) [0xca492a000000d38acd8942950000d142953d00000000d9b14ac9498a00cf71cd89459600cf71cd89d7453d41293e36390000ca492a00000000d63a95420000d142953d3e00000000d2893a00ce9500cc71d2893a45960000ce95d23a89d7453d3e41290000cb2dca492a000000cd898a00cd893d00d59600cd89d7453dd4d13dd04595423ed841293935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [319, 351, 319, 319, 447, 447, 508, 508, 471, 439, 487, 471, 439, 439, 479, 479, 319, 351, 415, 351, 319, 447, 501, 501, 487, 487, 247, 255, 447, 479, 375, 351, 447, 351, 351, 501, 501, 479, 503, 503]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_114.zip asks9_114).drop 26) [0xccad4a4600d0ad45954100cb71c9893d290000000000d28ac989ae00d28ac989caa14546954100cb71c9893d493e36390000000000d4953a41000000da954542000000cf89a146d645413d3e2900000000d495413a000000da954542000000cf89a146d645413d3e49000000dba141000000d9a13d42d741454600000000dba13d410000000000ce42a1958a3e000000ccadce95a1423d000000c9898ad3a1d19500d5a2c989d3a13d3e414a46000000000000c9894a8acea1953e0000c9894ad9a1cd953d42d7414529d8493935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [319, 255, 319, 255, 447, 383, 447, 383, 191, 319, 447, 447, 383, 191, 383, 383, 127, 383, 447, 447, 255, 127, 255, 127, 253, 381, 383, 253, 253, 255, 439, 439, 127, 471, 439, 447, 471, 471, 471, 479, 439, 439, 127, 351, 439, 447, 471, 471, 471, 479, 501, 487, 447, 447, 383, 383, 471, 471, 487, 375, 375, 127, 383, 471, 471, 501, 479, 503, 503]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_114.zip asks9_114).drop 27) [0xca4a29c9493539] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 509, 479, 479]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_114.zip asks9_114).drop 28) [0xc93935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_114.zip asks9_114).drop 29) [0xc9354541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 447, 447]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_114.zip asks9_114).drop 30) [0xcb4146000089000089000089953d454a29000000ca2a4145c929493935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 255, 255, 479, 479, 479, 447, 479, 479, 255, 255, 255, 509, 503, 503]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_114.zip asks9_114).drop 31) [0xcb42457d35c94136000049ca45c9413dcc39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 191, 447, 447, 415, 431, 495]) (by decide +kernel))

theorem certified9_114 : Tree.Certified (pack9_114.zip asks9_114) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

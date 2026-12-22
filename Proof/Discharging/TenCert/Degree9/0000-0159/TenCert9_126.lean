import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_3
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_126.zip asks9_126).drop 0) [0xca312e000000003100c931350000007d357189752d2949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 495, 503, 503, 503, 495, 495, 509, 507, 255, 255]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_126.zip asks9_126).drop 1) [0xc9492a312d000000ca312e4900000000357d490000710000003d0039008d8135312d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 479, 479, 495, 495, 503, 503, 503, 503, 509, 509, 507, 509, 509, 509, 509, 509]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_126.zip asks9_126).drop 2) [0xca492a2dc9294541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 509, 509, 447, 447]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_126.zip asks9_126).drop 3) [0xcd4aa14641000000c9ada1ce414245312d29000000ca2a312d0000cb312e00cf410000cca1ce4142452d2949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447, 447, 509, 507, 509, 509, 509, 383, 255, 383, 255, 255, 255, 255, 509, 509, 509]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_126.zip asks9_126).drop 4) [0x71312e490000c9592e00000071cc312e49290000710000cb2a49000000cea1410000cfa142cd414546ca49290000cb2a49000000cea1410000cfa142cd414546ca492971312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [247, 383, 247, 247, 255, 501, 501, 247, 383, 247, 247, 255, 501, 501, 503, 503, 501, 503, 505, 505, 509, 501, 501, 509, 509, 509]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_126.zip asks9_126).drop 5) [0x71312d290000000071312dc92949463e4100000000000071312d290000000071312dcb2949460000cd2a49cc2dca29413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 509, 471, 471, 471, 477, 471, 471, 471, 477, 477, 383, 471, 471, 471, 477, 471, 471, 471, 477, 477, 383, 479, 479]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_126.zip asks9_126).drop 6) [0x71312d290000000071312d000000ca42953dc94129493e] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 479, 479, 503, 503, 503, 509, 503, 503, 503, 509, 509, 479]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_126.zip asks9_126).drop 7) [0xc9312e492900000071312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 503, 509, 507, 509, 509]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_126.zip asks9_126).drop 8) [0xca2dc929413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 479, 479]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_126.zip asks9_126).drop 9) [0xcc592e31000000ca59492a0000000000d33ada39ce3d95423e000000cf893a3eda3941350000000000004ab142ad000000cf893a3eda3941ca5935d0492a312d00000000000000adcd45ce3d3e9542490000000000d3353a00000000b14a8acd4539ce3d95423ec959d1492e31000000000000cb898acd4539ce3d95423e000000cf893a3e0039000000cf893ad73d3e000000d23ece3d9542394900000000cf893a3dda393e000000cf893e3ada390000cf3a89da393d0000d33ada39ce3d3e954231352d0000000000d9464ad44535c9592e310000d646d445d12e31490000d84ad4453e00390000d84ad4453e000000d84a9600d84a3dd44500d84ad44500d84ad4453dcf893a3eda393531d5492d4129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 191, 239, 191, 479, 415, 247, 471, 501, 247, 415, 249, 501, 251, 251, 497, 505, 501, 399, 415, 351, 287, 287, 415, 351, 319, 287, 287, 447, 439, 375, 375, 423, 399, 415, 501, 485, 485, 415, 439, 447, 471, 375, 375, 415, 249, 251, 251, 447, 471, 399, 377, 377, 415, 249, 249, 415, 377, 377, 505, 501, 492, 492, 415, 252, 253, 253, 380, 253, 501, 492, 492, 415, 399, 380, 380, 415, 501, 500, 501, 501, 504, 505, 501]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_126.zip asks9_126).drop 10) [0xe7413ed73d893ae9394929000000000000000000d6893a0000e2aecead8a3900e08900d559cead393d3ea14100d559cead4535462a490000000000e3a1414a00000000dba1953d42e641454635000000e7413d00e74100e7413dd6893a35e939492900d35900d359ceaddf2a490000e64145000000e3a1464100e64145d4ad4ac959da49292e3100000000cda1414500cead00000000cc95413d000000d1a100ca59cead459541000000ea9542450000dd96cc95a1e845413d39d831462a4900000000000000dba195424a393d00000000dba100cb89dba13995423d450000cc953d00eb950000cb89393de3a14ae645414600e74100000000d095454289e7413de93949293e000000cda1414500cead000000cc95413d00000000e495453e410000e845413dd6893a000000000000e2aecead8a00ca59cead3d3ea14100ca59cead4546392a49000000cc95413d000000e6453e410000e645413dd6893a00000000e3a1414a00000000d2ada13d42e64145463900e741000000ec954542e7413d00e741000000e1954542e7413dd6893ae9394929000000000000dca1423d4aad0000ed3900ed393d3e0000dcad00e089ed393d3ea14146000000ed3900ed39e5953d42ad000000ed39ade83d3e0000dead3ee83da2cda141450000000000e2a1423dae000000ed39ae00ed393d3e00e2ae00e089ed393da1410000ed3900ed3900d939dba1953d420000ed3900e43aed39953ee83d414546ceadd82a4900000000eb9546e6453e4100000000cf49a14600cf4900cf49dba19545420000e74900dd96e749a146e645cc95413d00000000cf49954245000000e74946e645e4953e4100000000cf49a14600cf49e19545420000e74900cc95e34ae749a146e645413dd6893aed392931352d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [47, 175, 47, 271, 175, 191, 319, 431, 271, 127, 399, 271, 287, 319, 399, 335, 143, 95, 143, 335, 143, 159, 63, 399, 399, 63, 415, 399, 460, 348, 412, 188, 348, 348, 380, 428, 380, 188, 188, 125, 191, 189, 63, 124, 125, 125, 124, 159, 189, 125, 191, 93, 93, 125, 124, 173, 124, 159, 189, 189, 191, 191, 127, 125, 125, 125, 127, 391, 423, 431, 391, 455, 391, 399, 399, 373, 245, 373, 375, 245, 245, 245, 247, 421, 421, 421, 399, 391, 453, 453, 453, 500, 500, 375, 439, 439, 245, 245, 247, 421, 421, 453, 421, 399, 391, 453, 453, 453, 500, 245, 245, 245, 471, 407, 439, 407, 471, 183, 183, 119, 119, 119, 183, 183, 343, 375, 343, 247, 119, 375, 247, 183, 119, 247, 469, 245, 469, 311, 245, 500, 245, 469, 469, 469, 469, 469, 247, 500, 245, 245, 245, 471, 376, 248, 123, 121, 248, 248, 504, 504, 425, 395, 457, 457, 497, 249, 377, 377, 381, 249, 249, 249, 253, 497, 504, 504, 429, 381, 445, 429, 413, 445, 249, 249, 497, 253, 505, 505, 469, 471, 485, 485, 501, 501]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_126.zip asks9_126).drop 11) [0xcb49292e3100000000ca492a0000c9893acc392931352d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 509, 509, 503, 503, 509, 509, 507, 503]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_126.zip asks9_126).drop 12) [0xcb2e3100000000ca893a00c931393e352d2949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 495, 495, 447, 503, 507, 503, 255, 255]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_126.zip asks9_126).drop 13) [0xca2d0000c9492eca2d29313539] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 507, 509, 503, 479, 479]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_126.zip asks9_126).drop 14) [0xcb2d2900cb2d00ca2ec92d294946313539] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 509, 509, 509, 383, 503, 479, 479]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_126.zip asks9_126).drop 15) [0xd9a142e24546e341492900ce5900ccadd62a490000d0ad4ac959d449292e310000000000dc4a2900d7ccadae49d24546a1420000000000d331a2e445462a49000000c95900c959d0ad4aa2e24546e3492941000000000000d7aeccad42a10000ca59ccad0039a241e445462a4900000000dc4aa142e2454600000000c9593d0000c9593dd0ad4aa2e2454641000000ccadae0000daa2aed9a14246e245e341492900000000d5ada1420000d242a1450000d8adcba1a200cfa2cba145414600000000d7a142aee4450000000000003d0000df8d3e00de89dd8d3d3ae139007a71e07975a2aee4454146ccadd32a490000cd490000d0ad4acd4900d13ddc4acd49a142e2454600e349000000c9593dd0ad4a00cba1c95900d8adcba1c9593d00e5aec959000000de89dd8d75e6393adbaec9593dd0ad4aa2e34946e245412931352d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [350, 374, 350, 382, 126, 126, 254, 127, 255, 127, 127, 63, 127, 63, 127, 500, 476, 476, 477, 476, 477, 500, 500, 253, 380, 189, 63, 381, 127, 253, 252, 255, 63, 191, 125, 191, 127, 255, 183, 319, 311, 383, 127, 500, 373, 500, 373, 247, 127, 119, 183, 63, 127, 501, 500, 247, 375, 183, 183, 127, 501, 501, 502, 502, 247, 247, 501, 247, 247, 501, 501, 375, 247, 247, 375, 439, 439, 504, 504, 508, 505, 441, 441, 127, 505, 505, 501]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_126.zip asks9_126).drop 16) [0xc9492a2d0000ca492e000000cc89cb8d75cd393a2d2931353d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 503, 479, 509, 507, 509, 509, 509, 503, 503, 383, 383]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_126.zip asks9_126).drop 17) [0xca2e310000c931352d2949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 507, 503, 255, 255]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_126.zip asks9_126).drop 18) [0xca49292e3100000000c9492a000000a10000ad4500000039003ea10000ad0000a5000039003eada14541752931352d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 479, 479, 255, 255, 383, 255, 383, 479, 479, 383, 383, 383, 383, 383, 503, 509, 509, 503, 503, 509, 509, 507, 503]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_126.zip asks9_126).drop 19) [0xc9492a312dca294541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 509, 503, 509, 447, 447]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_126.zip asks9_126).drop 20) [0xcc49292e3100000000cb2a490000000000cd4acf49a146410000caada1ce41c94945422935312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 255, 255, 447, 255, 447, 447, 509, 509, 503, 503, 509, 509, 507, 503]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_126.zip asks9_126).drop 21) [0xc9492a312d000000ca492e3100000000009900008d3d0000004900469900008d00009500004900468d993d417535312d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 255, 255, 479, 479, 447, 447, 447, 255, 255, 447, 447, 447, 447, 447, 503, 503, 503, 509, 507, 503, 509, 509, 503, 509]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_126.zip asks9_126).drop 22) [0xcca1454100cb95000000dd4145000000d0592e2a00cdad00000000ce7dcb95a146410000ca59cdada1dc4145d2312a2d490000c9592e0000e0a1450000dea146d745412d000000d596cb9546a100e3a2d4a145d9414929423a3d000000cca141450000c9592e000000dfa142450000dea146d74541000000dfa142450000dea146d74541312d29000000d0592e2a00cdad000000e1a1410000dfa142dc414546d2312a2d000000000000cdadd195ae3e42a1460000d4a100d6a2d4a13e4245d9412949000000d3a14146d84500cdad0000cdadd0592e2a00000000d3a14146d84531cdad00000000ca59cdad42a100e2a2d3a14146d845d2312a2d49000000cfad4ac9592e0000000000c9599600d5cb95cfad964a46a142d845db412dda49293d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 254, 383, 127, 191, 127, 504, 504, 505, 253, 252, 63, 191, 253, 252, 252, 253, 508, 504, 505, 508, 253, 253, 255, 431, 431, 319, 303, 319, 431, 319, 191, 127, 175, 319, 175, 175, 127, 492, 489, 493, 493, 175, 127, 175, 319, 175, 175, 127, 175, 319, 175, 489, 493, 237, 237, 237, 431, 303, 63, 191, 175, 127, 175, 175, 489, 493, 492, 175, 461, 175, 127, 175, 492, 489, 493, 493, 237, 237, 431, 463, 431, 431, 431]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_126.zip asks9_126).drop 23) [0xc929493d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 447, 447]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_126.zip asks9_126).drop 24) [0xc959492a2d000000000099ca41460000cc4a42ca4145312dcb49293d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 447, 447, 447, 255, 509, 509, 510, 509, 509, 509, 495, 495]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_126.zip asks9_126).drop 25) [0xce592e2a49000000004500000000caa14aada200caa145d83d41314600cbad0000000000cbadaecf3d42a100000000cc893e0000caa1cc3e8939aea2d83d41d54546d0312a492d0000c9592e000000450000cdad4ad24541000000cdad424ad245d6413d4600000000d142a14ad2450000caa1a200c959cdad4ad24541000000cfa1cdad424ad245d6413d46312d0000000000cbadaed2453e890000d4cbadaed2458939d34146d73d49293a] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 431, 351, 383, 415, 415, 383, 127, 127, 127, 382, 127, 255, 127, 127, 383, 255, 381, 127, 127, 381, 381, 381, 381, 255, 505, 509, 445, 493, 493, 463, 383, 255, 381, 383, 253, 253, 255, 508, 253, 253, 381, 381, 255, 253, 253, 509, 255, 505, 509, 509, 509, 495]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_126.zip asks9_126).drop 26) [0xc959492a2d0000000000cb89393eca3d9542000000ce4acc45312d00cd46cc45494129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 509, 509, 447, 447, 447, 383, 383, 510, 509, 509, 509]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_126.zip asks9_126).drop 27) [0xcea141450000c9592e00000000d9a14a414600000000d795a13d42db4145000000000000d2ada1424a3d000000cd95a13d000000cc39893dd9a14a41460000000000dc893ea1390000d089950000d1ad39d795a13d42db4145312d29000000d3592e2a00cfad000000000000da893e3900d889df393da14100ca59cfad4546d4312a2d000000000000d695ae460000d6954245893e390000000000d09589000000cfadaed7958acc893942a146000000d5a1890000cb7d35cfad39de9542453ddd4129493a] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [351, 351, 415, 415, 319, 319, 383, 447, 415, 447, 319, 191, 383, 351, 447, 319, 383, 383, 431, 447, 415, 508, 431, 431, 447, 431, 253, 253, 255, 508, 505, 509, 509, 383, 351, 191, 127, 319, 447, 127, 319, 383, 191, 191, 191, 127, 255, 127, 127, 255, 383, 255, 127, 255, 381, 253, 381, 383, 253, 253, 253, 255, 505, 509, 253, 253, 253, 495]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_126.zip asks9_126).drop 28) [0xcba1412d45000000cd592e2a0000ccad3100cf312a2d490000c9592e000000000000000081393da1420000000081393dd6a141000000000081393dd7a142d4414546312d0000d0312e00004500000000d2953ea14600000000d396ca9546a1000000d396ca9546a181393d0000008100ce9500ce9581393e00008100d8a2d1a100d8a2d1a181393d4542d5412d4929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 431, 495, 495, 463, 463, 431, 495, 415, 367, 127, 191, 367, 127, 191, 431, 415, 447, 447, 383, 319, 319, 501, 505, 239, 239, 191, 191, 383, 239, 239, 191, 191, 239, 239, 191, 191, 255, 383, 255, 501, 505, 509, 501, 508, 509, 505, 509, 509, 253, 253, 509, 253]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_126.zip asks9_126).drop 29) [0xc9ad4acb45312d29000000ca312a2dcc2949463e41000000000000c9ad424acb452d29000000ca312a2dce2949460000d02a49cf2dcd29413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 509, 471, 477, 477, 351, 127, 127, 477, 477, 383, 471, 477, 477, 351, 351, 471, 477, 477, 383, 479, 479]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_126.zip asks9_126).drop 30) [0xcba14a414600000000caa195423dcc4145312d29000000c9312a2d000000ce42953dcd4129493e] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 479, 479, 503, 509, 509, 255, 383, 383, 383, 255, 255, 255, 255, 503, 509, 509, 479]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_126.zip asks9_126).drop 31) [0xc959492a2d0000000000cd893a0000ca898acb4539cc3d95423e000000d04ace45312d00cf46ce45494129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 509, 509, 447, 447, 447, 447, 383, 383, 447, 510, 509, 509, 509]) (by decide +kernel))

theorem certified9_126 : Tree.Certified (pack9_126.zip asks9_126) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

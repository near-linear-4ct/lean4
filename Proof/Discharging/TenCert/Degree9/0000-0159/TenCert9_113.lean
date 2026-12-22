import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_3
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_113.zip asks9_113).drop 0) [0xc9492a00000000cd7d353a00cb7d00cc7eca7d353936293d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 503, 503, 479, 503, 509, 509, 383, 383]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_113.zip asks9_113).drop 1) [0xc9492a0000000000ce7d3acc39893e0000000000b100490000ad0000b10049a5457d353a0000cd8acb897d000000b100490000ad0000b10049a5457eca7d35393d3629] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 383, 383, 255, 255, 255, 503, 495, 503, 255, 255, 255, 383, 383, 255, 255, 255, 503, 503, 479, 479, 479, 447, 447, 503, 509, 509]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_113.zip asks9_113).drop 2) [0xd1adcd95368939d83d3e464100000000d68942393ed73d00000000db8935d939363ed73d414500000000000000dd96cd95368939d83d3e464100000000d68942393ed73d00000000db8935d939363ed73d41450000000000cf7d00d47ecb7d353689393eda3d0000000000dd963689393ed83dcd95d546410000de35390000d24100000000d3897d3a42d241350000cf897dde350000d0957dde35d68942d94139363ed73d454a29000000cc89393d00cd950000000000ceadcd95368939d83dca2a3e464100000000d68942393ed73dca2a00d939000000db899600dc7ddb8935d939363ed73d4145c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [423, 431, 479, 487, 415, 189, 189, 189, 191, 125, 487, 189, 189, 191, 127, 191, 191, 191, 399, 399, 415, 415, 431, 407, 415, 415, 399, 487, 415, 415, 95, 487, 63, 63, 191, 159, 159, 487, 191, 191, 447, 175, 231, 487, 159, 191, 191, 191, 191, 223, 239, 191, 191, 191, 255, 255, 429, 485, 487, 413, 189, 189, 189, 191, 125, 487, 189, 189, 191, 253, 253]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_113.zip asks9_113).drop 3) [0xcb2dca492a000000ce89393d00000000d845893e39000000cd357d393d00000000d97d3a35000000d2453536d589393ed33d95420000000000000000cf954596d47d3a893500000000d78a967d450000cf9596d17d890000cc31710000cc3171d78a450000cf9596d67ecd7d8935393e000000d4897d3a0000cf9500d071da45d4897d3a3500db4ac949da45393d364129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 431, 471, 463, 487, 503, 495, 471, 479, 431, 431, 431, 431, 471, 479, 431, 479, 487, 431, 471, 439, 479, 463, 431, 487, 415, 503, 447, 431, 495, 415, 479, 415, 447, 351, 351, 351, 319, 319, 447, 319, 319, 319, 319, 508, 508]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_113.zip asks9_113).drop 4) [0xd989393e000000d4893a35df393da141000000de953d42000000d5ad953edd3d414546360000000000d0897d3a3d00000000cc95413d000000d0893e41000000d8954a00de954542000000d64aa146d089dd45413d7d3a350000000000d2a195424500000000d18995d6a14a460000ca357d0000cda135d189d5ad9545413e000000000000cb897dd295a1464a0000ca357dde9545420000dfa10000daa28acb89d6a14a46dd45413d3936290000000000d0897d3a3d00000000cc95413d000000d0893e4100e045d089000000d396cc95a146d089dd45413d7d3a35000000000000d242a195ae000000d189d2a195424500c9290000db8a35d989a10000cf89d7957d0000ceaddc957eca7d354541463e00000000cb89c92942a14600000000cead7e3500ceadca357dde9542450000cb89c929dfa146dd45413d393649] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 127, 351, 351, 479, 479, 319, 191, 319, 191, 383, 351, 471, 463, 471, 447, 431, 191, 447, 351, 447, 447, 447, 319, 383, 383, 415, 415, 447, 127, 447, 431, 479, 415, 471, 471, 471, 463, 487, 503, 495, 463, 503, 191, 447, 255, 127, 351, 351, 319, 351, 191, 383, 255, 319, 319, 367, 351, 351, 447, 319, 127, 383, 319, 383, 383, 319, 415, 191, 447, 127, 351, 319, 255, 447, 431, 479, 415, 471, 471, 471, 463, 487, 503, 495, 463, 503, 381, 381, 415, 381, 381, 383, 445, 463, 501, 445, 445, 447, 253, 253, 255, 503]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_113.zip asks9_113).drop 5) [0xca453dc941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_113.zip asks9_113).drop 6) [0xca3e41000000ca3e410000ca3e41753539c93d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [467, 467, 467, 467, 467, 475, 475]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_113.zip asks9_113).drop 7) [0xca353a00c935393d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [499, 475, 463, 379, 379]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_113.zip asks9_113).drop 8) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_113.zip asks9_113).drop 9) [0xc9492a00000000ca353a413d00000075353929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [499, 499, 499, 475, 463, 475, 475, 505, 505]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_113.zip asks9_113).drop 10) [0xd1893acf393ece3d41450000000000d1893acf393ece3d41450000003dcf393e00cb95cd46410000cc4100cc41d1893acf393ece3d454a290000000000d13a89cf393ed03d464100ca2a000000cb95960000ca2a96d1893acf393ece3d4145c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [489, 463, 459, 479, 411, 249, 175, 175, 191, 251, 251, 427, 399, 411, 123, 187, 187, 447, 235, 235, 159, 251, 251, 489, 489, 411, 249, 249]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_113.zip asks9_113).drop 11) [0xc9492a0000000000cd893a0000ce358a39ca3d95423e000000000075cb35893a0000007535393e0000cc3a89cf450000007535393d4129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [499, 499, 499, 491, 431, 499, 499, 499, 499, 503, 491, 491, 415, 499, 447, 431, 415, 379, 379, 447, 505, 505]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_113.zip asks9_113).drop 12) [0xcb353ecc3d893a0000007535392900ca2ac92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [505, 499, 499, 499, 475, 479, 491, 491, 505]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_113.zip asks9_113).drop 13) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_113.zip asks9_113).drop 14) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_113.zip asks9_113).drop 15) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_113.zip asks9_113).drop 16) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_113.zip asks9_113).drop 17) [0xca45c9413dcb39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [427, 427]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_113.zip asks9_113).drop 18) [0xcb45413d0000cb45410000ca95cf454200cdcb4546cc4900cb45ce4ac94929413d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [251, 251, 315, 315, 427, 427, 427, 427, 431]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_113.zip asks9_113).drop 19) [0xcfca959646a14acb45420000cd4a46cc45412900000000c92942a100cea1c9294146cb45493d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [251, 251, 319, 191, 251, 251, 127, 383, 127, 191, 255, 319, 505, 491, 491]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_113.zip asks9_113).drop 20) [0xc93d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [491, 491]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_113.zip asks9_113).drop 21) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_113.zip asks9_113).drop 22) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_113.zip asks9_113).drop 23) [0xcc42893e39cd3d4500cb46ca45414a29000000ce39cd3d4145c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [491, 251, 251, 251, 443, 431, 447, 431, 251, 251, 505]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_113.zip asks9_113).drop 24) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_113.zip asks9_113).drop 25) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_113.zip asks9_113).drop 26) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_113.zip asks9_113).drop 27) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_113.zip asks9_113).drop 28) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_113.zip asks9_113).drop 29) [0xc939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [491]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_113.zip asks9_113).drop 30) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_113.zip asks9_113).drop 31) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507]) (by decide +kernel))

theorem certified9_113 : Tree.Certified (pack9_113.zip asks9_113) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

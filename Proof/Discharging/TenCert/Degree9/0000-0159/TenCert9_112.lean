import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_3
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_112.zip asks9_112).drop 0) [0xca2ac9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 507]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_112.zip asks9_112).drop 1) [0xca2a49c9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 509, 507]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_112.zip asks9_112).drop 2) [0xcc3da1420000cd42a145000000008d3d00008100008900008d813d39a2000000008139ad00008d00008900008d81393d45413146000000000000cbadcc3dae42a10000cd42a145000000008d3d00008100008900008d813d39a20000008d3d00008100008900008d813d3945413146ca2a49c9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [477, 477, 493, 463, 477, 477, 477, 477, 477, 477, 477, 493, 463, 477, 477, 477, 477, 477, 255, 445, 191, 381, 383, 191, 191, 505, 255, 477, 477, 493, 463, 477, 477, 477, 477, 477, 381, 477, 477, 493, 463, 477, 477, 477, 477, 477, 255, 319, 191, 381, 191, 127, 505, 255, 507]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_112.zip asks9_112).drop 3) [0xca2ac9292d3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 507, 383, 383]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_112.zip asks9_112).drop 4) [0xca2ac9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 507]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_112.zip asks9_112).drop 5) [0xca2d4a2900c929494245000000ce464a2900c929490000cc2a2d00ca2dcd4a29000000000000007d358d3d00008d00008d3d8931cb2ac9292d494541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [477, 477, 477, 479, 493, 493, 493, 479, 479, 505, 507, 507, 253, 507, 191, 191, 255, 191, 191, 507, 255, 191, 447, 447]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_112.zip asks9_112).drop 6) [0xca2a2d00c92d294541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 509, 507, 447, 447]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_112.zip asks9_112).drop 7) [0xca414500ca4100cb3dca414549c9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 255, 253, 253, 507]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_112.zip asks9_112).drop 8) [0xca2ac9292d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 507]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_112.zip asks9_112).drop 9) [0xcf3d000000004500c98949364600caa1d23e41cf3d3900000000450000cbadaed045493a4600caa1d23e41cf3d0000000000cdad4a42a1000000ce42a1ccad4a29d045d349460000d4a246d045d129d349caa1d23e41cf3d3935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [159, 127, 287, 287, 95, 349, 95, 31, 31, 351, 407, 343, 351, 343, 343, 471, 351, 407, 407, 343, 343, 471, 351, 471]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_112.zip asks9_112).drop 10) [0xcc890000ca2dc9492ad2294235393d000000cda1d03e39350000cc890000ca2dc9492ad129363900cb71cf3ace39353d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [455, 500, 500, 487, 471, 287, 343, 343, 380, 380, 319, 343, 343, 351]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_112.zip asks9_112).drop 11) [0xcf4a2900c9294936413d39000000cc3a413d00000000cb89cd413ece3d4a2900ca2ac929493935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [253, 415, 415, 255, 253, 471, 471, 471, 247, 255, 247, 503, 471, 471, 503]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_112.zip asks9_112).drop 12) [0xcd893e00000000ad453600cd890000cb2dca492a0000b100490000b10049a10000490000b10049ad00000049d2a5b10000d3b14ac949ada1452936413d39000000d13a413e00000000ad453a00cc71cf3a413d0000d0413e00ce410000ad00000000adce4149b1a5453d0000d0413e0000b10000a5453dcb2dca492a0000b10049000000a50000a5c949b14a450000a10000ad45cd89d0413e0000ce41a500000000a1ce41a54ab1c94900000000ce41a14ab1c9490000d34ab1c949ad00ce41000000a1d3adce414ab1c949a5453d293935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 127, 255, 127, 255, 127, 127, 127, 255, 255, 127, 127, 127, 255, 127, 255, 287, 287, 287, 319, 159, 159, 159, 159, 191, 159, 159, 191, 252, 252, 252, 253, 476, 413, 380, 380, 253, 252, 380, 380, 380, 476, 413, 455, 343, 343, 343, 471, 471, 471, 415, 119, 127, 119, 119, 127, 119, 119, 127, 119, 119, 119, 119, 127, 119, 119, 127, 500, 500, 487, 343, 343, 343, 471, 407, 415, 471]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_112.zip asks9_112).drop 13) [0xd63a8900d5ca9596410000cf4589d2413d3ed03900d14100000000cd89423a3ecf3dd141450000000000cd89423a3ecf3d4500000000ce42953a3ed43d000000cc954200cd8900cbadcc95cd89423a3ecf3d454ad1412900000000ce42953a3ed33d00000000cc95cd89423a3ecf3dc92945d14149d03935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [151, 151, 151, 415, 31, 31, 159, 415, 279, 407, 407, 415, 415, 31, 31, 159, 415, 183, 159, 159, 191, 247, 181, 151, 151, 415, 245, 407, 407, 471, 407, 407, 471]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_112.zip asks9_112).drop 14) [0x3d0000ce959600ce953d413e00cd89000000cb2dca492a000000d58acd8942950000cd89d242953d00000000e346e1b14ac9498a00d68acf71cd89459600d08acf71cd89dc453d41293e36390000cb2dca492a00000000da3a95420000d242953d3e000000ce9500cc71d3893ae2ce9500d88acc71d3893a459600cc7100d496ce95d33a89dc453d3e4129000000d7d23d95423e00000000490000ad00dbb149468a0000b1df49453e00d08acd89dc453d4100000000004ab142ad0000000000b1ad463e00e046dc453d41cb2dca492a0000decd898a00d08acd893d0000cd89e4458ad99600d08acd89dc453dd7d23dd14595423edd41293935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [319, 287, 319, 319, 447, 415, 253, 252, 252, 252, 253, 413, 252, 253, 253, 380, 253, 444, 252, 252, 252, 252, 253, 252, 253, 445, 413, 380, 380, 415, 471, 423, 423, 423, 407, 471, 415, 311, 343, 407, 343, 287, 415, 500, 500, 423, 423, 255, 247, 439, 471, 311, 343, 439, 343, 343, 500, 500, 415, 487, 471, 471, 479, 471, 471, 479]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_112.zip asks9_112).drop 15) [0xcc95413d00cb89000000000000e495423d450000cfa100daad45950000d28acb89a1e0453d414600004500004500000000cb898acfa1d3ad4a4600d171cb89daad459541000000e4954542000000dd4aa146e04541d171cb893d290000000000cb89ae8a0000cead42459546000000ceadae00cead4546000000dc8acb89ae00dc8acb89cda145469541000000e4954542000000d28aa146e04541d171cb893d493e3639000000000000e49542453d0000de953a0000d989a1e0453d41463e00000045000000cda19545000045de953a410000000000d6a146954a00e495454200000000d896cc95894a00dd4ad989a146e045413d3e2900000000cda1454100000000d489954245000000d489ae00cead4546de95413a00000000d695a14600e3a1e49545420000c92900ca71d989a146e045413d3e49000000000000d7ad4aa1423d000000db958a00cb893d3ee5a14100000000d6a1953e00cb89e3a13d42e141454600000000cc953d414a000000db953e00cb89e5a13d410000000000d642a1958a3e0000cb8900cb89d3add695a1423d000000d3adcb898adda1db9500d28adfa2cb89dda13d3e414a4600003d00000000dccb894a8ad6a1953e0000d0adcb894ae3a1d5953d42e1414529e2493935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [319, 127, 127, 447, 351, 319, 319, 319, 191, 319, 447, 415, 319, 191, 319, 319, 63, 351, 447, 447, 191, 127, 191, 127, 127, 127, 127, 255, 189, 125, 351, 319, 381, 189, 125, 447, 447, 125, 127, 191, 127, 125, 127, 423, 183, 119, 407, 407, 191, 127, 439, 343, 407, 383, 383, 407, 351, 319, 407, 407, 407, 415, 415, 183, 287, 439, 191, 119, 343, 191, 127, 287, 127, 319, 343, 343, 407, 351, 407, 343, 287, 415, 437, 183, 469, 469, 343, 319, 183, 469, 127, 415, 423, 423, 111, 455, 423, 431, 439, 439, 375, 127, 343, 343, 383, 383, 343, 287, 407, 383, 447, 471, 383, 231, 423, 111, 335, 423, 319, 359, 311, 447, 119, 127, 343, 343, 343, 343, 437, 245, 373, 245, 469, 343, 319, 343, 245, 127, 415, 487, 471, 471, 471]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_112.zip asks9_112).drop 16) [0xc9492a000000cd95413e0000cb9500cc96ca9541423d293935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 383, 383, 383, 383, 447, 509, 509, 503, 503]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_112.zip asks9_112).drop 17) [0xca4500ca45cb4a29c9493539] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 253, 471, 471]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_112.zip asks9_112).drop 18) [0xca492a00000000adc949b14a00000000cb893d000000008999ce3d3e95b1ccad4ac94945cd41293539] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447, 447, 447, 447, 447, 255, 255, 255, 255, 255, 255, 509, 509, 479, 479]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_112.zip asks9_112).drop 19) [0xc97139360000000000cba1424a46cd450000cf3a3ece3d412900000000000000893aaeca3da142cd4546000000cf3a3ece3d46cd454149cc3935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479, 127, 471, 479, 479, 383, 439, 439, 383, 479, 479, 439, 319, 127, 383, 501, 487, 503, 503]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_112.zip asks9_112).drop 20) [0xc9492aca293d393541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 509, 383, 503, 503, 383]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_112.zip asks9_112).drop 21) [0xc9492a0000a10000ad45000000a10000ad0000ada1453e41293935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 383, 383, 383, 383, 383, 479, 383, 383, 383, 383, 509, 509, 503, 503]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_112.zip asks9_112).drop 22) [0xcb4239453500c9350000ca3936c9354541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 439, 447, 439, 447, 439]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_112.zip asks9_112).drop 23) [0xca492a00cb4ac9492945393541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 509, 509, 447, 503, 503, 447]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_112.zip asks9_112).drop 24) [0xcc713936000000953d0000000089000099000095893d41450000000089000099000095893d41450000cdadcf41460000ce41950000ce4195890000008d8900ce4100008dce4189953d454a29000000cbad41460000008d3d000089000099000095893dca2a4145c929493935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [477, 477, 445, 415, 477, 477, 191, 191, 191, 127, 255, 255, 415, 415, 415, 415, 415, 415, 415, 479, 415, 479, 127, 127, 223, 223, 191, 191, 223, 223, 255, 255, 477, 477, 445, 415, 477, 477, 253, 253, 471, 471, 471, 487, 503, 503]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_112.zip asks9_112).drop 25) [0xc9492a000089000089000089953d293935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479, 479, 479, 479, 479, 509, 509, 503, 503]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_112.zip asks9_112).drop 26) [0xce42453a7d0000004900cbadce42457d35cc413600000000ca95364a2900c92949cd45cc413dcf39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 63, 431, 191, 191, 319, 191, 191, 407, 431, 431, 399, 399, 487]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_112.zip asks9_112).drop 27) [0xd14595427d353600000000d3953e00cc7dd43e4542363900000000da49000000d07d3a4a293645cd95420000ca492a0000000045d84ac9497e00d27ecc7d353629000000492a000000d8c949b14a3629cd95d94542393d000000d5453d00d5450000d7d54546d6497e00d7d54546d649353d393600d7d54546cb2dca492a00000000cf717d35360000cc7d0000000000dbb14ac9497e723100000000d746dbb14ac9497e317100d27ece95cc7d353e3639000000cd95d07d3a00cd9500cf71cd95d03a7d353600d746d84ac949393dd5452941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 399, 407, 407, 423, 487, 407, 255, 191, 439, 427, 175, 191, 439, 431, 431, 415, 487, 431, 415, 431, 495, 253, 253, 253, 501, 444, 444, 444, 487, 63, 127, 375, 63, 317, 317, 311, 63, 127, 375, 375, 317, 317, 287, 287, 127, 63, 487, 319, 319, 415, 319, 447, 319, 487, 447, 319, 447, 415, 431, 495]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_112.zip asks9_112).drop 28) [0xd04541000000d1a1450000d3a146d04541423d000000d1a142450000d3a146d04541000000d3a14641ce453d39000000d1a145420000d24a46d045410000000000d596cb9546a14a0000d4a24ad1a1450000d24ad3a146d04541423d000000000000cd95a1463e4a000000cd954ad1a13e45420000d24a46d045410000000000d5cb959646a14ace45420000d3a1d24a46d045413d392900000000d045413a7d00000000d1a145420000d3a146d045417d350000cf3a00cb9500cc71cb95cf3a7d35423d00000000c92942a1460000c929d3a146410000c929d1a142d04145000041000000ca2ac92942a100ca2ad3a1c9294146ce453d394936] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [253, 253, 319, 191, 127, 127, 191, 447, 191, 383, 191, 447, 447, 383, 463, 471, 487, 447, 447, 383, 447, 447, 447, 471, 431, 431, 463, 463, 255, 127, 383, 127, 191, 255, 319, 127, 383, 319, 255, 319, 319, 447, 383, 447, 255, 447, 255, 127, 447, 255, 383, 127, 447, 255, 447, 127, 383, 447, 447, 447, 253, 255, 253, 191, 255, 191, 383, 191, 191, 255, 191, 191, 447, 445, 445, 503]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_112.zip asks9_112).drop 29) [0xca71313500003500ce71cb3dcc357d3a36000000d04145000000cdadd041464a0000d13e4ad041cf3d452900d041c92900d242cf3dc929d04145493639] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 255, 447, 255, 127, 127, 255, 253, 253, 503, 495, 471, 471, 463, 463, 463, 495]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_112.zip asks9_112).drop 30) [0xc9492a00000000cb3dcc357d3a000000000000000095993e42000000459900cf99d2453e41317100009900ce994100d142d041453d7e00cd7eca7d35393629] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 495, 495, 503, 495, 479, 479, 503, 509, 509]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_112.zip asks9_112).drop 31) [0x45000000d8ad4a42da453d000000d5cca1a24aad0000d0a2cca1ad45d93d41460000000000ca7d35394a46000000ca7d353945000000cca1a20000dd3ecca1aed1ad4a000000dc7d3a35000000d43e7d0000d73e7eca7d35363900d0a2cf4acca1ad4546410000db4a46da45d9413d2900000000000000cdadaedf457d3a35000000d3897e3500ce89ca357d3900000000cca1d63e7d3a350000cca1ce897d0000cca1d73e7eca7d35394146000000000000cb89ae00cb89d2a142c929357d0000c929cb89aede4239da453a46d9413d3649] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 383, 191, 191, 383, 471, 471, 479, 383, 415, 471, 431, 471, 415, 471, 479, 471, 415, 415, 479, 479, 351, 383, 479, 479, 479, 383, 503, 127, 383, 255, 351, 351, 351, 351, 495, 351, 479, 351, 319, 383, 127, 255, 383, 351, 351, 351, 351, 351, 351, 383, 383, 253, 381, 255, 381, 381, 381, 127, 127, 381, 381, 255]) (by decide +kernel))

theorem certified9_112 : Tree.Certified (pack9_112.zip asks9_112) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

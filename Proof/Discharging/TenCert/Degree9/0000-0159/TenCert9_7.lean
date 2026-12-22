import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_0
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_7.zip asks9_7).drop 0) [0xca2a2dc92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [510, 510, 255]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_7.zip asks9_7).drop 1) [0x8900d189cc36392900000000ca323a8900d18939462d000000d32acf29d0ad4ace4546cb3631000000d0ad4ace45460000cf4ace45462900d23a89c93935cd49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 223, 351, 351, 223, 127, 111, 111, 127, 463, 455, 479, 463, 127, 463, 455, 463, 489]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_7.zip asks9_7).drop 2) [0xc93631000089003935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479, 479, 495, 495]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_7.zip asks9_7).drop 3) [0xc9363100008900393500ccadcd2acb294aca49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [254, 223, 223, 223, 239, 239]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_7.zip asks9_7).drop 4) [0xc93631000089003935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479, 479, 495, 495]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_7.zip asks9_7).drop 5) [0xca294ac949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_7.zip asks9_7).drop 6) [0xc9] = true :=
  by decide +kernel

private theorem part7 : Tree.checks ((pack9_7.zip asks9_7).drop 7) [0xd6490000d336dc3dadd6493900d132d54500d54500d94ad545b1d132add649350000d94acf2eb1d54500d846d54500d846d94ad545b1cf2eadd6493100d545d6490000004ad545add649b1d0320000d846add545d64900d94ad54500d846d94ad545add649b135ca310000d545add64900004500d94ad545add649b1ca31cc35dc3d39cd2a2d00d545d74ad649ce2e00d545d74ad649dc3dd336ce2e39c92d0000dc3d3900d846add545d74ad649d2363100ce2ed132c92dcb31cc3900cc39d846add545d74ad6493529000000d846ad31d64900d94adb46d649b10000cd2ad846add64900d94ad649db46cd2ab12d0000d2363100db463500d846add7d649d7d649b14a29d545d43d42da41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [31, 31, 15, 15, 31, 30, 31, 31, 30, 31, 28, 31, 27, 15, 15, 15, 3, 3, 14, 14, 14, 14, 15, 31, 30, 30, 31, 6, 7, 6, 7, 29, 28, 28, 30, 24, 24, 24, 256, 8, 256]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_7.zip asks9_7).drop 8) [0xd3454900cd320000cb393dd141d34549350000d34945d14100cf42d141d2393d3100cc2e0000c94945d141d23d390000c94945d14100d239cf42d1413dce36310000d042c94945d14100c949cf42d141cb393d35290000d042d34945d141000000d3454935ca31cf42d141d2393d2d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [31, 31, 15, 31, 31, 31, 31, 31, 15, 79, 31, 79, 31, 195, 30, 94, 31, 158, 31, 216, 202, 201]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_7.zip asks9_7).drop 9) [0xcb393dcd323500d14100cf42d141d2393d310000d141d23d3900d14100cf42d1413dce36310000d04542d14100cf42d141cb393d352900ca3100cc2ac92935d14100cf42d141d2393d2d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [287, 350, 335, 287, 287, 287, 271, 335, 335, 455, 287, 350, 474, 474, 458]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_7.zip asks9_7).drop 10) [0xc9] = true :=
  by decide +kernel

private theorem part11 : Tree.checks ((pack9_7.zip asks9_7).drop 11) [0xcc2a49350000d442a1310000d442a1cd2a2d00ce2eca2d0000d442a1d0363100d54a00d54ad442a1c94935290000cd2a2d00000045d54ac94935000045d54ac9493129000000cc2a493500cf2e00d2b1d34549310000000000004546b1ad00d2b1d3454935cb31cd2a2d00ca2d000045d54ac94935000045d54ac9493129d4a142d6393dd141] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [31, 31, 31, 31, 263, 31, 30, 30, 31, 30, 30, 270, 31, 284, 284, 284, 263, 31, 31, 31, 31, 271, 286, 286, 31, 31, 271, 271, 331, 286, 286, 286, 286, 348, 348, 331]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_7.zip asks9_7).drop 12) [0xca393dc941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [351, 351]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_7.zip asks9_7).drop 13) [0xca393dc941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 383]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_7.zip asks9_7).drop 14) [0xce2ecf32d4413500d036cb35d44131290000cd2ac929d44135ca312d0000d63dce2e2900d441d63d2d00d441d63dd03631cc3539000000d63d2d00d63dd03631cc3539d3add52ad2294ad149] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [206, 206, 233, 222, 207, 207, 203, 233, 222, 207, 207, 219, 207, 222]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_7.zip asks9_7).drop 15) [0xb10000a545d23200d5b100d5b145d232cd2a493500000046b10000b10000b1a545d02e00000000d7a14146a5d5b10000d741a10000d7a141a5d5b14549310000d549b10000d549b100d741a145d13200000000d7a14146a500000000d7a14146a5490000d8ad4a000000d7a141a546d549b1000000494100000000ad41a5d549b10000d549b1000000a500d549b142add741a14535cb31ce2a2d0000b10049000000a5d6c949b14a45cf2eca2d0000d7a141000000a1410000a10000d9a2add7a14146a500000000d7a14146a5d64ab1c949000000d741a6a10000ad0000add7a141a50000d741a1c9490000a10000d9a2add7a141c949a5d6c949b14a45350000d7a141000000a1410000a10000d9a2add7a14146a500000000d7a14146a5d64ab1c949000000d741a6a10000ad0000add7a141a50000d741a1c9490000a10000d9a2add7a141c949a5d6c949b14a45312900d436da3d00d436da3dcd2a490000a10000ad450000b10049d7a10000490000b10049add7a14541da3dd436cf2e2900000046a10000a10000a1ad45ce2aca29000049000046d549b1d7a10000d549b10000b100d5b149add7a145ce2aca2941da3d2d00000046a10000a10000a1ad45cb2d0000b100490000490000b1004946a1000049000000a5c949b1a10000b100490000d6b14ac949a1ad4529000000b14600d5b149d7a10000d5b1490000b100d5b149add7a145cb2d00000000d9a2ad46a500d64ab1c949d7a10000d64ab1c9490000d9a2a500d64ab1c949add7a1452941da3dd33631cc3539] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [79, 79, 95, 79, 95, 79, 79, 95, 95, 95, 78, 78, 78, 79, 78, 78, 78, 78, 78, 79, 95, 79, 79, 95, 79, 79, 95, 79, 79, 79, 79, 95, 95, 79, 79, 79, 95, 334, 334, 334, 334, 334, 334, 334, 78, 78, 78, 78, 79, 78, 79, 78, 78, 334, 334, 334, 334, 334, 334, 334, 67, 67, 71, 67, 67, 67, 67, 71, 323, 323, 323, 327, 448, 448, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 223, 223, 95, 95, 223, 223, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 223, 223, 95, 95, 223, 223, 95, 95, 95, 95, 95, 95, 95, 95, 95, 195, 195, 199, 195, 195, 199, 94, 94, 94, 350, 94, 95, 94, 94, 94, 95, 94, 94, 94, 94, 94, 222, 222, 223, 94, 94, 222, 222, 94, 94, 222, 222, 326, 199, 198, 198, 198, 94, 94, 95, 95, 94, 94, 222, 222, 220, 220, 220, 220, 220, 220, 220, 216, 217, 216, 216, 216, 217, 450]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_7.zip asks9_7).drop 16) [0xca3631c93539] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [239, 239, 479]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_7.zip asks9_7).drop 17) [0xca3631c93539] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 479]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_7.zip asks9_7).drop 18) [0xcb2aca294ac949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_7.zip asks9_7).drop 19) [0xb100492900cb3d2d00cb3dca3631c93539] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [463, 463, 239, 239, 255, 491, 479]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_7.zip asks9_7).drop 20) [0xca294ac949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_7.zip asks9_7).drop 21) [0xca3631c93539] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 479]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_7.zip asks9_7).drop 22) [0xc9] = true :=
  by decide +kernel

private theorem part23 : Tree.checks ((pack9_7.zip asks9_7).drop 23) [0xce32add449350000000045b1cd2eadd4493100004900000045add449b1ca310000d145add4490000004ad145add449b135cb2a2d000045d54ad449cc2ec92d00d145d54ad449cf36310000add145d54ad449352900d449000000004aadb1d449350000490000d24aadd449b13100d395d4490000004aadd449d395cb2ab12d0000add5d449d2d449b14ad39529d14542d041] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [63, 191, 62, 63, 63, 63, 190, 190, 190, 190, 188, 189, 189, 189, 424, 63, 191, 47, 43, 47, 62, 63, 62, 63, 191, 46, 46, 47, 46, 46, 60, 60, 60, 62, 312, 61, 298]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_7.zip asks9_7).drop 24) [0xca4945c941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 191]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_7.zip asks9_7).drop 25) [0xc941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_7.zip asks9_7).drop 26) [0xd141ce4500cf4ad141ce45cb2e290000000000ca2ad0ada142c929464ad141ce452d000000d0ad464ad141ce4500000000ca2a4a00cc9500ca2ad0ad4aa14642d141ce452d00000000cc9546a142cf4ad141ce45293500000000cc9546a142000000d0ad00d22ad0ada14246cf294ad141ce4531cd49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [62, 63, 63, 63, 63, 127, 191, 127, 63, 127, 191, 127, 62, 63, 191, 191, 63, 63, 60, 63, 61, 47, 175, 63, 47, 47, 47, 169]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_7.zip asks9_7).drop 27) [0xd03200d032cc2a4935000000d395a24500d29500cf2ed749d29545a10000daad45d9a1cf2e00d6b1d9a1d745494131000000d395a24500d2950000d4963dd29545a1000000daadd749a245d9a1cb3100000046d649b100daadd7490000dbb14adaadd749a245d9a13541cd2a2d000000d29545a100000000d8b14ac949a245d9a141ce2eca2d000000d395a24500d2950000d4963dd29545a10000d84ac949b10000d8b14ac9490000daadd8b14ac949a245d9a141d1363100000000d84ac949b1953d00000000d8b14ac949953d0000d5963dd395a2450000d4963dd295000000daadd8b14ac949d4963dd29545a100004900d84ac949b10000daadd8b14ac94900daad00daadd8b14ac949a245d9a141352942] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 191, 191, 191, 191, 127, 127, 351, 319, 319, 319, 319, 191, 191, 319, 319, 191, 191, 319, 319, 255, 239, 175, 191, 191, 175, 367, 351, 303, 303, 431, 431, 235, 239, 427, 427, 363, 427, 427, 255, 255, 190, 190, 191, 190, 238, 430, 430, 382, 351, 318, 318, 446, 446, 191, 252, 444, 380, 318, 318, 446, 446, 504, 504, 490, 319]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_7.zip asks9_7).drop 28) [0xcb2aca294ac949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_7.zip asks9_7).drop 29) [0xcc2a493500cf2e00d1b100d1b100d1b145a5493100cb3100000000d149b1a1410000a10000a141a535cd2a2d00ce2eca2d00000000b10049a1410000d2b1c9494aa5d0363100000000d24ab1c949a14100000045d2b1c9494aa53529] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 255, 255, 383, 383, 239, 255, 239, 239, 255, 383, 383, 491, 382, 382, 382, 383, 254, 254, 383, 383, 494, 255, 255, 255, 508, 508, 508, 491]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_7.zip asks9_7).drop 30) [0xc9] = true :=
  by decide +kernel

private theorem part31 : Tree.checks ((pack9_7.zip asks9_7).drop 31) [0xd349000099000000994641ce32d349350000cd2eadd34900000000004aadd349b1d045429900000000b1ad46cd2ed349d499413100ca3100004900000045add349b13500000000004aadd349b1d04542990000004500d04500d045b1ad46d349d49941cb2a2d00cc2ec92d000045d54ad349cf363100d045d54ad349350000cf3631000045d54ad349350000add5d349d2d349b14ad0454299000045d54acc2ec92d00d045d54acf363100d146d045d54a35d349d4994129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 143, 139, 143, 159, 191, 159, 191, 399, 399, 159, 143, 159, 395, 158, 158, 158, 158, 158, 158, 159, 159, 158, 414, 158, 158, 159, 158, 158, 398, 156, 156, 156, 157, 158, 159, 159, 158, 414, 412, 159, 408, 408, 217, 408, 409, 456]) (by decide +kernel))

theorem certified9_7 : Tree.Certified (pack9_7.zip asks9_7) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

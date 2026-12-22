import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_2
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_65.zip asks9_65).drop 0) [0xd632362e2900ca292d00000000d4398900009500d439893dd0362e2900d036ca292d31000000d2652ecb31320000008900390000d5893acc393d2e00008900390000d5893acc393dd32e32cb31290000008900390000d5893acc393dcb31ce2a32ca292d3500cd2a00cd2a0000008900390000d5893acc393d410000d53a89cc39000000399500008d00d53a95cc39893d45cd2a323500cd2ad036cb353100000000cf65d139453236000000890039000095000095cc39893d4500009900008d3d0000d53a89cc3900000095d5893acc393d41000000000099413e9500d53a89cc390000390000009941cc399500d53a00d53a8d00d53a95cc39893d45323500000000994100008d0000d43989953d45d036cb3531cd2a2dc92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [459, 458, 426, 426, 426, 426, 426, 234, 478, 415, 415, 414, 414, 414, 414, 414, 478, 414, 414, 414, 478, 415, 222, 222, 222, 223, 222, 190, 190, 190, 191, 474, 474, 474, 411, 474, 474, 475, 250, 482, 234, 490, 490, 490, 475, 410, 410, 474, 474, 410, 475, 474, 218, 219, 218, 218, 219, 250, 506, 490, 222, 223, 222, 222, 223, 251, 219, 223, 219, 219, 223, 219, 223, 219, 219, 223, 251, 252, 249, 251, 235, 207, 207, 207, 207, 207, 251, 250, 235, 235, 235, 251, 235]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_65.zip asks9_65).drop 1) [0xd132362e2900c9292d00000000cf398900009500cf39893dcd362e2900cd36c9292d31000000d22a2eca31320000008900390000d0893acb393d2e00008900390000d0893acb393dce2e32ca31290000008900390000d0893acb393dca3132cc2ac9292d35] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [478, 479, 478, 478, 479, 507, 475, 479, 475, 475, 479, 475, 479, 475, 475, 479, 507, 506, 506, 507, 491, 463, 463, 463, 463, 463, 507, 506, 491, 491, 491, 507, 491]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_65.zip asks9_65).drop 2) [0xd3a1d245ad4a000000e04a2acf3936000000d3a14aad000000d5a241d1a1ad45000000000099a24100d041a145e04a2a652e460000da4a0000d1a1da4aad4500cf39000089000000003d893a95d465cf3932364600000000009941a1da4ae145460000da4ae14546cf39dd32362e2900000000009941a1000000d7a241d3a1adcc2a4adf4546c9292d00000000d3a1d245ad4ace36000000d3a14aad0000ce36d1a1ad45000000d041a1ce3645e04a2acd652e460000da4a000099000000db3989009599410000d5a241d1a1da4aad4546ce3600da4a0000000099a2410000d3ad00d3ad9941a1da4ae14546ce362e2900000000009941a1000000d7a241d3a1adcc2a4adf45ce3646c9292d310000e02a4a0000000099a2410000d3ad00d3ad9941a100000000e232ca319542990000000099a22ee232ca314100e232ca31d041a14500000000009941a132ca31e02a0000e02a2ee232ca314500d3a1000099000000890039009599d7a241d3a132ca31e02ad245ad4a4600da4a00009900000000008900399600953d9900d7ad00d7ad99a241000000890039003dd3ad0000d62e32ca31d3ad9941a1da4a0000000089003999410000990000994195e12ee232ca310000d5a241d1a1da4ae12ee232ca31ad45462900cc2a000000009941a1000000d7a241d3a1adcc2a4adf450000990000cc2a9900cc2a00cc2a99a2410000d3adcc2a00d3adcc2a9941a10000000099a2410000d8ae00d8ae9941a10000000000dc89cb393aca319542990000890039003dca310000dc3a89cb39de9599d7a241d3a1adcc2a4adf453246c9292d35d949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 223, 191, 159, 159, 223, 159, 223, 191, 191, 191, 62, 62, 63, 62, 62, 126, 126, 62, 62, 63, 62, 62, 126, 63, 63, 191, 251, 251, 122, 59, 59, 187, 123, 127, 251, 251, 315, 315, 315, 443, 347, 347, 475, 443, 443, 59, 59, 63, 31, 31, 95, 63, 63, 63, 63, 95, 95, 223, 63, 63, 63, 63, 191, 127, 187, 219, 219, 223, 187, 187, 191, 251, 378, 377, 58, 58, 63, 122, 123, 187, 186, 186, 250, 249, 187, 190, 191, 190, 62, 62, 63, 62, 62, 126, 126, 127, 127, 235, 235, 106, 43, 43, 63, 107, 123, 47, 47, 63, 47, 47, 111, 111, 127, 235, 235, 299, 331, 331, 299, 299, 315, 107, 123, 171, 232, 120, 233, 376, 249, 121, 121, 233, 488, 488, 123, 235, 235, 106, 43, 43, 63, 107, 111, 99, 103, 43, 43, 63, 107, 107, 459, 451, 451, 459, 451, 459, 483, 235, 363, 123, 123, 171, 170, 170, 234, 234, 106, 235, 235, 362, 235, 107, 107, 480, 481, 481, 233, 488, 488, 111]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_65.zip asks9_65).drop 3) [0xd26500d039d732362e2900ce2aca292d00cf3600cf3600000000390000003d3ad43989994100000000d64ab1c94900a14299000000d489393e003d000000003d893a00d48939c949994195cf362e2900ce2acf36ca292d31000000000089003999410000d1653a9500cd49d82e2acb31320000000000d53a89cc3999410000d589cc3900d589cc393d3a95cb3132ce2a2d000089003900003900000000d3322ecb31ca2d00a2963d00d53a89cc39994100003d0000d589cc3900d589cc393d3200d589cc3900d589cc393dd3322ecb31ca2d3a952935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [475, 475, 475, 475, 507, 479, 479, 479, 415, 475, 475, 479, 479, 415, 415, 415, 415, 415, 478, 478, 478, 479, 478, 446, 446, 506, 504, 504, 475, 474, 474, 475, 443, 443, 506, 490, 399, 415, 399, 399, 415, 431, 415, 399, 431, 431, 175, 175, 447, 431, 463, 415, 479, 463, 463, 431, 431, 491, 490, 490, 483, 483, 491, 490]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_65.zip asks9_65).drop 4) [0xcc362e2900c9292d3100000000004145000045a5a129000000cb2a32c929a12d350000000000cd45ad2d323500ca3531d02acf294ace49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [251, 127, 254, 251, 251, 239, 254, 251, 191, 127, 127, 127, 127, 127, 191, 254, 251, 239, 251, 251, 239]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_65.zip asks9_65).drop 5) [0xcf32362e2900c9292d0000000000b100490000004500b195a5a1cd362e2900cc2ac9292d31000000d02e2aca3132000000008900390000003d0089a59599ca3132cc2a2d00003d00890000ce3a89cb390000b10049000039003d00003dcb3989a595992935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [415, 415, 415, 479, 479, 127, 127, 255, 479, 479, 319, 319, 351, 446, 415, 478, 382, 478, 478, 479, 382, 507, 506, 506, 507, 506, 367, 127, 239, 431, 239, 239, 255, 431, 507, 506, 491, 491, 491, 507, 491]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_65.zip asks9_65).drop 6) [0xcf2a4a00cd4100cd41c94aad46cb450000cd4146cb45cc4a29ce2dca49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 127, 191, 63, 127, 127]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_65.zip asks9_65).drop 7) [0xd13a89cc39323500ce36cb353100cd2a000089003900cd2a00d13a89cc39323500cd2ace36cb35312d000000d03989000039d23236ca2d2e000000390000d44ad345c9493ad03989ca2d2ece36310000cf322ecb31ca2d00d13a89cc393529] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 475, 475, 207, 479, 463, 463, 491, 459, 483, 459, 459, 491, 490, 479, 478, 475, 475, 475, 490, 490, 479, 478, 506, 490]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_65.zip asks9_65).drop 8) [0xcf32362e2900c9292d0000cb3646000000cd4ad04546cb362e290000cb3646c9292d310000ce3a89ca3935cc49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479, 491, 255, 127, 383, 507, 491, 255, 491, 491, 491, 507, 491]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_65.zip asks9_65).drop 9) [0xca294ac949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_65.zip asks9_65).drop 10) [0xca4aad46cc4500000000c9362e3100008900393546cc45cd4a29ce2dcb49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 223, 223, 239, 251, 239, 255, 254, 126, 127]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_65.zip asks9_65).drop 11) [0x890039323500ca353100000000ce3a89cb39323500cc36ca35312d000000cf3236c92d2e000000cd3989c92d2ecc36310000ce3a89cb393529] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479, 463, 463, 507, 491, 491, 507, 491, 479, 479, 507, 491, 506, 478, 478, 479, 507, 491]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_65.zip asks9_65).drop 12) [0xca362e2900c9292d31000089003935cb49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479, 479, 507, 495, 507, 507, 495]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_65.zip asks9_65).drop 13) [0xca294ac949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_65.zip asks9_65).drop 14) [0xd23936322e2a00000000e84aadce492e2a00cc39d4650000000045b1adce49df2e2a3235000000d065ce492e2ad136cb3531000000d2393632cf2a00cc39cf2a00004500e54500e746e545b1add949cf2a3235000000004900000045add949b13d39d136cf2acb35312d000000d239323600000000dbc949b14ae5453dd236390000dbc949b14ae545d565de3632ca2d2e00cc390000ade545e64ac949320000ade545ddc9494ad8322eca2d350000dbc9494ab1e545d1360000adddc949dbc949b14ae545d136ca2d2ecb35312900000000e946da4932350000adda49cb3531b100cf2a0000cf2ab100004900e946d949cf2ab132350000d136cf2ab1cb35312d0000000049dbc949b14aca2d2e0000ade6c949dbc949b14a350000ad0000e046adc949dbc949b14a3129e545d33d42000000d7322e6500d23900d239d66532360000dce545ad46ce490000d239360000cd3dd23639d73265ce492e2ae335e131e22de42941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [450, 450, 448, 448, 200, 201, 449, 451, 450, 456, 449, 31, 95, 31, 95, 31, 95, 15, 15, 15, 267, 266, 27, 31, 31, 31, 282, 91, 266, 26, 31, 31, 282, 266, 30, 15, 31, 27, 11, 27, 31, 27, 31, 283, 3, 7, 3, 7, 259, 259, 267, 267, 267, 10, 10, 11, 10, 10, 266, 266, 30, 30, 30, 30, 282, 266, 266, 266, 264, 266, 266, 24, 24, 24, 25, 280, 26, 27, 282, 282, 266, 266, 266, 266, 266]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_65.zip asks9_65).drop 15) [0xcb3d42d0412e2900c9292d000000cb3d42cf4132000000cb3d42cf412e0000cb3d42cf41cc2e322900c9290000cb3d42ce41322d3500ca3500ca350000cb3d42cd412e290000cb3d42cd412d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [95, 31, 95, 31, 219, 218, 95, 31, 219, 95, 31, 95, 31, 251, 95, 31, 219, 203, 95, 31, 219, 203]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_65.zip asks9_65).drop 16) [0xca2e3229000000c93d42cc41322d3500000000c93d42cb412e290000c93d42cb412d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 319, 479, 319, 475, 478, 479, 319, 475, 475, 475, 478, 463]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_65.zip asks9_65).drop 17) [0xc9] = true :=
  by decide +kernel

private theorem part18 : Tree.checks ((pack9_65.zip asks9_65).drop 18) [0xcb3631ca353900cda1000000cc362e2900c9292d00000000ce4ab1cf492e2900c9292dcb3631ca35cda139423d00d229d02d00d229d02d31d13500d229d02dd135d33100cc36d229d02dd331ca35393d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [490, 459, 346, 331, 299, 47, 47, 315, 299, 299, 299, 315, 299, 287, 303, 303, 351, 351]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_65.zip asks9_65).drop 19) [0xca31c935393d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 479, 383, 383]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_65.zip asks9_65).drop 20) [0xcc362e2900c9292d31cb35390000000000cb392d323500ca3531adcf2ace294acd49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [251, 223, 251, 251, 239, 254, 251, 239, 251, 251, 239, 223]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_65.zip asks9_65).drop 21) [0xd72e2a323500cb353100000000d549b10000d549b1000000a500d549b141a145ce2a323500ce2acb35312d000000d26532ca2d2e000000b100490000d6b14ac949452e0000b100490000d6b14ac94945d32e32ca2d35000000b100490000d6b14ac94945ca2dd0362ecb35312900d13600d136000000b100490000ad0000a50000a5c949b1a145410000d64ab1c94900000049a50000ad00d64aa5c949b1453dd1362e2900d136ce2aca292d00000000cf65cd492e2a3d000000b100490000a50000a5c949b1453d0000a10000ad450000d64ab1c9490000490000b10049ad000049d4a500d64ad4a5c949b1a145410000000000a14146a500d64ab1c949000049000000a141c949a500d64a00d64aad00d64aa5c949b1453d2e2900000000a1410000ad0000d549b1a5453dce2aca292dd03631cc3539] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [235, 234, 362, 362, 362, 362, 362, 458, 239, 127, 127, 111, 111, 111, 111, 111, 239, 111, 111, 111, 239, 127, 223, 207, 207, 79, 79, 95, 79, 79, 223, 207, 335, 335, 335, 351, 235, 235, 235, 123, 235, 235, 251, 459, 488, 490, 490, 458, 490, 239, 107, 107, 235, 235, 107, 239, 235, 203, 203, 203, 203, 331, 331, 203, 203, 207, 459, 491, 490, 207, 223, 207, 207, 223, 475, 219, 223, 219, 219, 223, 219, 223, 219, 219, 223, 475, 455, 455, 475, 474, 222, 222, 222, 350, 223, 222, 222, 222, 475, 459, 474, 474, 474, 475, 459]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_65.zip asks9_65).drop 22) [0xd12acb294ac949ca4500d035ce31cd2dcc46cf29c949ca4541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [171, 191, 191]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_65.zip asks9_65).drop 23) [0xcc2a323500cb35312d000000ce322eca2d350000cd362ecb3531290000000000000049ad2a323500cb3531b10000000000000049ad95b1cc2a323500cc2acb35312d000000cfc949b14aca2d2e00000049cfc949b14a3500000049cfc949b14a3129d3454200d235d03100cc2ad235d0312dd129d34541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [426, 426, 191, 191, 191, 191, 191, 191, 175, 191, 443, 442, 190, 190, 190, 318, 191, 443, 427, 442, 191, 190, 191, 442, 443, 427, 191, 303, 443, 315, 315, 303, 315, 318, 443, 303, 318]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_65.zip asks9_65).drop 24) [0xca2dc929494541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [510, 255, 255, 447]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_65.zip asks9_65).drop 25) [0xcdada146cf294ad1410000cbadcf294a0000d2323500c93531d02d00cc95cf4a29caada1d1414542ce49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 378, 379, 363, 63, 191, 63, 191, 127, 127, 319]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_65.zip asks9_65).drop 26) [0xcb2a323500ca35312d000000cd322ec92d3500cc36ca35312942] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 507, 507, 495, 507, 510, 507, 495, 510, 383]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_65.zip asks9_65).drop 27) [0xcd41460000c946adce2acc294acb45ca49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 95, 223, 127]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_65.zip asks9_65).drop 28) [0xcf2e2a323500ca353100000000990000004900469941cb2a323500cb2aca35312d000000ce3632c92d2e000000990000004900469941320000990000004900469941cd322ec92d35000000990000004900469941cc36c92d2eca353129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [399, 207, 207, 399, 399, 415, 475, 411, 219, 219, 411, 411, 415, 411, 219, 219, 411, 411, 415, 507, 459, 459, 475, 474, 414, 222, 223, 414, 414, 415, 475, 459, 474, 474, 474, 475, 459]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_65.zip asks9_65).drop 29) [0xcf2a2e323500ca353100000000cb2a4ad045323500ca35312d0000ce4a0000d132c92dad45350000cc362eca35312946cd49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [463, 507, 475, 351, 127, 463, 475, 223, 127, 507, 463, 475, 475, 475, 507, 463, 383]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_65.zip asks9_65).drop 30) [0xca4500cb4a29cc2dc949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 223]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_65.zip asks9_65).drop 31) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479]) (by decide +kernel))

theorem certified9_65 : Tree.Certified (pack9_65.zip asks9_65) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

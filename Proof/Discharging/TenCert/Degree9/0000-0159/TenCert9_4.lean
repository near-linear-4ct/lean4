import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_0
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_4.zip asks9_4).drop 0) [0xc9] = true :=
  by decide +kernel

private theorem part1 : Tree.checks ((pack9_4.zip asks9_4).drop 1) [0x45b1add841dc4900004500d74500d94ad745b1add841d032dc49350000d94ab1ce2ed745000000dab24a46d74500df46d94ad745b1ce2eaddc49d8413100d745dc4900004500d94ad745addc49b1cf32000000dab24a00dd3d0000000089993edd3d9500dd3d0000000089993edd3d95dab24a46add745dc49000000dd3d0000000089993edd3d95ae46d94ad74500df46d94ad745addc49b135ca31d841cc2a2d0000add745de4adc49cd2ec92d00dd3d000099000000d39a42890000cd2ed032c92d4200d24289993edd3d9500dd3d0000000089993edd3d9500dd3d000099000000d39a42890000cd2ed032c92d4200d24289993edd3d95dfb146add745de4adc493500dd3d0000000089993edd3d95d136cb3500d136cb3500dd3d0000000089993edd3d95d136cb35dfb146add745de4adc4931d841290000000045b1add841dc4900ce2ed74500003d00d7454200d94ad745b1ce2eaddc49d841310000000000004aaddc49b19942dd3d0000000000004aaddc49b19a4200004900000045addc49b1000000004aaddc49b10000490000d94aaddc49b19a423edd3d00000000004aaddc49b1d7454200d745dc490000004ad745addc49b100d745dc49000045000045d94aaddc49b142dd3d3e9995d841cc2a2d00cd2e00d745de4adc4931c92ddd3d00cd2e00d745de4adc4931c92d000045de4adc49cd2e0000add745de4adc4931c92d3edd3d00000045de4adc4931c92d0000addedc49d9dc49b14ad74542000045de4adc49cd2e0000add745de4adc4931c92d000000dfb146add745de4adc4942dd3d3e9995d84129d689db36d5353ad439] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [143, 159, 143, 143, 159, 131, 135, 143, 159, 143, 159, 391, 143, 159, 131, 135, 143, 387, 143, 387, 142, 142, 142, 142, 142, 142, 143, 142, 143, 142, 143, 143, 142, 398, 142, 142, 142, 142, 142, 143, 143, 142, 142, 142, 143, 142, 142, 142, 143, 143, 142, 398, 398, 142, 143, 143, 142, 398, 398, 204, 204, 140, 140, 204, 192, 192, 192, 193, 143, 143, 143, 143, 159, 207, 143, 143, 143, 143, 159, 159, 155, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 155, 159, 159, 159, 159, 159, 159, 159, 195, 199, 222, 158, 158, 158, 158, 159, 222, 222, 158, 158, 158, 158, 159, 158, 158, 158, 158, 159, 222, 222, 222, 198, 198, 198, 198, 221, 220, 220, 220, 220, 221, 216, 216, 216, 216, 192, 192, 192, 193]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_4.zip asks9_4).drop 2) [0xcf2ed032d5413500d136cc35d54131290000ce2aca29d54135cb312d0000d745cd2a3500d541d7453100d541d745cd2a2dc92949000000d7453100d745cd2a2dc92949d489d636d3353ad239] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [206, 206, 451, 207, 222, 222, 220, 451, 222, 207, 207, 219, 207, 222]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_4.zip asks9_4).drop 3) [0xcc2a2d00cd2ece32c92dd34129350000cf36cb35d34129ca2d3100d289d436d1353ad039] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [463, 463, 478, 475, 478, 478, 463]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_4.zip asks9_4).drop 4) [0xddad4a460000db4ad94546cd2e2900000000d2ad41a100cc2ac929ddad4ad94546cf322d0000d945000000df2a41a1d945ddad4ad0324600cc2a00cc2a0000d3ada2cc2a4100d2adcc2a000000d699953e00e0953dd2adcc2a41a1000000d5aea24100d4ae000000d699953e00e0953dd4ae41a1ddadcc2a4ad945462d00db4a0000000000e1e03d3e429995ad0000000000cd2ed032c92d008995993e000000cd2ed032c92d9699e0953dad00000000cd2ed032c92d008995993e00e0953dd3ada24100000000953d99d2ad00000000cd2ed032c92d960089990000cd2ed032c92d9ad699953e0000cd2ed032c92d99e0953dd2ad41a1db4ad9454629350000df2adb294a0000000000e1e03d3e429995ad000000d136cb3529ca2dad0000d136cb3529ca2dd3ada24100000000953d99d2ad00ce2e00000000d136cb35960089990000d136cb359ad699953e0000d136cb3599e0953d29ca2dd2ad41a1000000d5aea24100d4ae000000d699953e00e0953dd4ae41a1df2adb29ddad4ad9454631d749000000ddad4a460000db4ad94546cd2e2900000000ce2e41a1d94500ce2e00ce2e00d4aece2e41a1d945ddad4a4600db4a000000d3ada24100d2ad000000d699953e00e0953dd2ad41a1db4ad9454629310000c9294a000000d3ada24100d2ad000000d699953e00e0953dd2ad41a1000000d4ae41a1cc2ac929ddad4ad945462dd749dc89de36da353ad839] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [78, 78, 78, 15, 15, 15, 31, 79, 79, 79, 79, 79, 95, 15, 15, 15, 31, 79, 79, 79, 79, 95, 332, 76, 76, 76, 78, 78, 79, 67, 71, 448, 448, 79, 30, 30, 30, 31, 94, 94, 94, 94, 15, 31, 15, 31, 31, 15, 31, 287, 31, 92, 31, 31, 31, 31, 79, 94, 79, 94, 95, 159, 31, 31, 31, 95, 95, 95, 27, 31, 27, 31, 31, 27, 31, 287, 31, 31, 31, 31, 31, 31, 31, 91, 31, 31, 31, 91, 31, 159, 31, 91, 31, 31, 159, 95, 159, 31, 31, 31, 95, 95, 30, 30, 30, 31, 94, 94, 94, 94, 30, 30, 30, 31, 94, 94, 94, 94, 95, 88, 88, 88, 88, 93, 70, 71, 71, 71, 71, 67, 71, 448, 448, 79]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_4.zip asks9_4).drop 5) [0xcf2e2900ce2aca29d1322d00d23200d232cd2a490000000000e4b14a450000e1454600e5e14546b1ad4100000000d8a1450000e1454600e5e14546b1ad96420000d4a1450000e1454600e5e14546b1ad000000e4b14a4500e14500e5e14546b1ad0000d4a1450000d6a14600e5e14546b1ada296413d990000000000d4a1450000e1454600e5e14546b1ad9a3e4100000041e6000000e4b14ad4a1450000d5a1e1454600e5e14546b1add789413e4299e23d95000000e3ada146dcb1dd4549ce2a2d00000000000000953d99d44145a100000000000000cf2ed232ca2d9600a23d4199000000e600cf2ed232ca2d0089413e4299e23d95b24a00cf2ed232ca2ddf4aa1e145ad460000e546ad0000e5ad46a100e1ad00000000953d99d441e1ada145de4ab1c949293500d336cc35d02e00dcb1dd45d02ecd2a49cb2d00000000d336cc3545a1000000d336cc35b24a00d336cc35df4aa1e145ad460000e546ad0000e5ad46a100e1ad00d336cc35e1ada145de4ab1c94929310000d02e00d02ecd2a493100cf2e00000000df4aa1e145ad460000a10000e1ada145de4ab1c949312900d132cb31ce2aca292ddb89e036da353ad939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [454, 207, 207, 207, 207, 207, 207, 207, 223, 451, 460, 460, 451, 207, 223, 223, 223, 223, 223, 207, 207, 223, 223, 207, 223, 223, 223, 220, 460, 159, 159, 159, 159, 223, 223, 223, 223, 223, 219, 159, 219, 159, 159, 159, 159, 219, 159, 159, 159, 159, 223, 223, 159, 159, 159, 159, 223, 223, 223, 222, 222, 223, 222, 222, 223, 223, 223, 222, 414, 414, 414, 159, 158, 223, 158, 159, 414, 415, 415, 159, 158, 223, 158, 159, 222, 222, 223, 223, 223, 159, 158, 223, 158, 159, 159, 158, 223, 158, 159, 414, 415, 159, 158, 223, 159, 159, 159, 415, 414, 472, 472, 454, 451, 451]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_4.zip asks9_4).drop 6) [0xcb36ca353ac939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_4.zip asks9_4).drop 7) [0xca353ac939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_4.zip asks9_4).drop 8) [0xca2e310000000000a500d4a5453e95000000a545000000a54541d5953d3500000000009500d5953d00ada146a5000000953d000000953d41d4a545312900cb320000000000a500d4a5459900893e95000000a545000000a54541d5953d35c9312d0000000095000041d5953d3129000095000041d5953d2dd089d236ce353acd3900000000a5000041d4a545352d0000a5000041d4a5453100d089d236ce353acd39d1add32acf294acc49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [206, 94, 94, 94, 95, 94, 94, 94, 95, 206, 220, 143, 143, 143, 159, 143, 143, 143, 159, 199, 206, 159, 31, 159, 31, 31, 31, 159, 31, 31, 95, 159, 159, 159, 199, 95, 31, 95, 31, 31, 31, 95, 31, 31, 159, 95, 95, 95, 159, 31, 159, 31, 31, 31, 31, 31, 95, 159, 159, 199, 220, 220]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_4.zip asks9_4).drop 9) [0xd03200d032cc2a49350000d7953d0000000000cf2e0000b100d4b14549ad96420000a5413d0000004500b100893ed73d9599310000d7953d000000000000000049450000d44945b1ad35cb3196420000a5413d0000004500b100893ed73d9599cd2a2d00ce2eca2d0000d7953d0000004500b141000000b100000000d5b14ac949a1ad45000049000049b10000a5c9490000b10049000000a5d5b14ac949a1ad4596420000b1004900004500b1a5413d000000490000a54500d54ac949b100004500b1893ed73d9599350000d7953d0000004500b141000000b100000000d5b14ac949a1ad45000049000049b10000a5c9490000b10049000000a5d5b14ac949a1ad4596420000b1004900004500b1a5413d000000490000a54500d54ac949b100004500b1893ed73d959931290000000000413d00003d95993100ce2e0000d7953d0000000000b100000000d5b14ac949a1ad4596420000a5413d0000004500b13ed73d959931290000d7953d00000000cd2aca2996420000a5413d0000004500b13ed73d95992dd389d636d2353ad139] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [271, 271, 143, 415, 399, 271, 398, 399, 287, 399, 287, 287, 271, 271, 143, 415, 399, 271, 143, 159, 271, 271, 271, 143, 399, 287, 399, 287, 287, 451, 398, 398, 398, 398, 399, 334, 451, 287, 287, 159, 31, 31, 31, 159, 159, 415, 287, 159, 159, 31, 31, 95, 159, 159, 159, 31, 31, 95, 31, 31, 31, 31, 159, 159, 159, 159, 287, 287, 287, 159, 287, 287, 287, 159, 415, 287, 287, 287, 287, 159, 31, 31, 31, 159, 159, 415, 287, 159, 159, 31, 31, 95, 159, 159, 159, 31, 31, 95, 31, 31, 31, 31, 159, 159, 159, 159, 287, 287, 287, 159, 287, 287, 287, 159, 415, 287, 287, 451, 414, 286, 286, 158, 415, 414, 286, 158, 286, 158, 158, 158, 286, 398, 414, 287, 414, 287, 287, 414, 286, 286, 158, 415, 414, 286, 158, 286, 159, 412, 286, 414, 287, 414, 287, 287, 472, 472, 451]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_4.zip asks9_4).drop 10) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_4.zip asks9_4).drop 11) [0xcd36cb353aca390000cd36cb353aca39ce2acc294ac949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 223, 223, 223]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_4.zip asks9_4).drop 12) [0xc92a2d0000b100492900cc89cd36cb353aca39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [463, 223, 223, 223, 478, 478]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_4.zip asks9_4).drop 13) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_4.zip asks9_4).drop 14) [0xcb353aca390000cb353aca39cd2acc294ac949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 223, 223, 223]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_4.zip asks9_4).drop 15) [0xc92a2d0000b100492900cc89cd36cb353aca39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [463, 223, 223, 223, 478, 478]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_4.zip asks9_4).drop 16) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_4.zip asks9_4).drop 17) [0xc9] = true :=
  by decide +kernel

private theorem part18 : Tree.checks ((pack9_4.zip asks9_4).drop 18) [0xcf32d549350000d3450000d34546b1adcd2ed5493100ce3200004500d34500d7d34546b1add54935ca31cb2a2d00cc2ec92d000000004146add345d64ad54935000000004146add345d64ad54931290000cd2ed549d289310000d3450000d34546b1add549d289cb2a2d00cc2e0000add345d64a31c92dd549d28929d436d1353ad039] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [207, 223, 451, 206, 223, 207, 206, 460, 466, 223, 223, 255, 223, 223, 223, 255, 223, 451, 223, 222, 222, 222, 454, 220, 223, 221, 220, 472, 451]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_4.zip asks9_4).drop 19) [0xcb36ca353ac939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_4.zip asks9_4).drop 20) [0xca322d0000cb3246000000d2adc92a4ace45462d0000d04ace45462935000000d42ad029d2ad4ace454631cc4900000000d2ad4a460000d04ace45462931000000d2ad4ace45462dd189cc49d336cf353acd39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [335, 95, 351, 95, 351, 462, 462, 127, 455, 95, 95, 351, 95, 351, 95, 95, 127, 473, 127, 455, 455]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_4.zip asks9_4).drop 21) [0xcb36ca353ac939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_4.zip asks9_4).drop 22) [0xce36cb353aca390000cb353aca39cdadcf2acc294ac949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [222, 223, 223, 223]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_4.zip asks9_4).drop 23) [0xcb36ca353ac939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_4.zip asks9_4).drop 24) [0xcb2aca294ac949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_4.zip asks9_4).drop 25) [0xca353ac939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_4.zip asks9_4).drop 26) [0xca294ac949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_4.zip asks9_4).drop 27) [0xca353ac939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_4.zip asks9_4).drop 28) [0xc9] = true :=
  by decide +kernel

private theorem part29 : Tree.checks ((pack9_4.zip asks9_4).drop 29) [0xd2493500cc2ed24931000000d0450000d04546b1add24935ca31cb2a2d00c92d0000add045d34ad249350000add045d34ad24931290000cf893100cf89cb2a2d0000d045d34a31c92dd249cf8929d136ce353acd39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [207, 455, 462, 462, 467, 223, 223, 223, 223, 455, 222, 223, 223, 222, 462, 476, 476, 455]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_4.zip asks9_4).drop 30) [0xca353ac939] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_4.zip asks9_4).drop 31) [0xc92a4acc45462d0000ce4acc45462935000000d0ad4acc454631ca4900cf89ca49d136cd353acb39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [463, 351, 223, 351, 223, 351, 223, 223, 127, 477, 463]) (by decide +kernel))

theorem certified9_4 : Tree.Certified (pack9_4.zip asks9_4) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

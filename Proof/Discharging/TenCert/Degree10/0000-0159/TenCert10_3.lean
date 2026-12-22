import TenMask
import DFlat.Cartwheel.AllWords10
import NineAsksPack10_0
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack10_3.zip asks10_3).drop 0) [0xc94d49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [895, 895]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack10_3.zip asks10_3).drop 1) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [959]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack10_3.zip asks10_3).drop 2) [0xc9] = true :=
  by decide +kernel

private theorem part3 : Tree.checks ((pack10_3.zip asks10_3).drop 3) [0xc92e310000ca45522dcc4d4acb49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [639, 511, 894, 894, 639]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack10_3.zip asks10_3).drop 4) [0xc9] = true :=
  by decide +kernel

private theorem part5 : Tree.checks ((pack10_3.zip asks10_3).drop 5) [0xc9] = true :=
  by decide +kernel

private theorem part6 : Tree.checks ((pack10_3.zip asks10_3).drop 6) [0xc9] = true :=
  by decide +kernel

private theorem part7 : Tree.checks ((pack10_3.zip asks10_3).drop 7) [0xc9] = true :=
  by decide +kernel

private theorem part8 : Tree.checks ((pack10_3.zip asks10_3).drop 8) [0xc9] = true :=
  by decide +kernel

private theorem part9 : Tree.checks ((pack10_3.zip asks10_3).drop 9) [0xc9] = true :=
  by decide +kernel

private theorem part10 : Tree.checks ((pack10_3.zip asks10_3).drop 10) [0xc9] = true :=
  by decide +kernel

private theorem part11 : Tree.checks ((pack10_3.zip asks10_3).drop 11) [0xc9] = true :=
  by decide +kernel

private theorem part12 : Tree.checks ((pack10_3.zip asks10_3).drop 12) [0xc9] = true :=
  by decide +kernel

private theorem part13 : Tree.checks ((pack10_3.zip asks10_3).drop 13) [0xc9] = true :=
  by decide +kernel

private theorem part14 : Tree.checks ((pack10_3.zip asks10_3).drop 14) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [511]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack10_3.zip asks10_3).drop 15) [0xc9] = true :=
  by decide +kernel

private theorem part16 : Tree.checks ((pack10_3.zip asks10_3).drop 16) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [767]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack10_3.zip asks10_3).drop 17) [0xc9] = true :=
  by decide +kernel

private theorem part18 : Tree.checks ((pack10_3.zip asks10_3).drop 18) [0xc9] = true :=
  by decide +kernel

private theorem part19 : Tree.checks ((pack10_3.zip asks10_3).drop 19) [0xc9] = true :=
  by decide +kernel

private theorem part20 : Tree.checks ((pack10_3.zip asks10_3).drop 20) [0xc9] = true :=
  by decide +kernel

private theorem part21 : Tree.checks ((pack10_3.zip asks10_3).drop 21) [0xcea92d5200c92d51b54ed14d4a0000000000cdc1a92d5200c92d5100cca900c92d00000000cbc1c2cca9913e310000cbc1c2cca93551b54ed14d49d245cf410000d14d4a000000cca90000cca9c251b54ed14d49d245cf41d33e390000000000d02d5200c92d51b54ed14d4a000000d02d5200c92d5100cca90000cbc1c2cca951b54ed14d49d245ca39cf413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [543, 735, 543, 351, 351, 351, 607, 351, 351, 351, 863, 607, 863, 799, 735, 607, 863, 735, 863, 863, 543, 735, 543, 735, 783, 847, 851, 543, 351, 607, 607, 351, 351, 607, 351, 607, 351, 351, 863, 607, 863]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack10_3.zip asks10_3).drop 22) [0xcf413d0000cb2e51cd36390000000000c9393ea949000000c939a9493dcf41d1454a350000000000d2393ea949000000ca39a9493dcf41d1454acc2e310000000000d2393e46a9000000ceb5d2393ea9494acf41d145d03d2d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [863, 991, 671, 863, 991, 575, 575, 895, 990, 671, 862, 990, 991, 671, 862, 639, 990, 671, 862, 990, 991, 671, 862, 639, 1016, 1016, 986, 1010]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack10_3.zip asks10_3).drop 23) [0x3dc941ca45] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [863, 863]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack10_3.zip asks10_3).drop 24) [0x3dc941ca45] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [863, 863]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack10_3.zip asks10_3).drop 25) [0xc9] = true :=
  by decide +kernel

private theorem part26 : Tree.checks ((pack10_3.zip asks10_3).drop 26) [0xd341000000d0914542d3413d00d7cc3d3ed341ce3639000000d19145420000d24291cf3acb393e0000d0910000d44d4a0000005100d44d4ead49d0914542cb393dd34135000000d1914542000000ca353ad29142d7393e0000d0910000d44d4a0000005100d44d4ead49d0914542cc393dd341cd2e310000000000000049a9d44dad390000000049a9d44dad3591000000000051004ead49d44d390000000051004ead49d44d35d19145420000c931cf353a0000d545cf353ad29142d7393ed341d63d2d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [911, 911, 919, 927, 799, 415, 415, 863, 799, 799, 415, 415, 863, 799, 911, 863, 863, 863, 863, 863, 863, 863, 863, 975, 927, 927, 798, 414, 415, 798, 798, 799, 926, 926, 910, 911, 926, 926, 990, 927, 798, 414, 415, 798, 798, 799, 926, 926, 927, 911, 926, 990, 927, 986, 922, 986, 923, 978]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack10_3.zip asks10_3).drop 27) [0xca2e31c92d51] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [1022, 1022, 511]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack10_3.zip asks10_3).drop 28) [0xcb914542cc4100cc41cd3e39000000ca914542c939cc413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [927, 991, 991, 991, 927, 991, 991]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack10_3.zip asks10_3).drop 29) [0xb9c1523500cc2e3100000000cd914542ce4100ce41d03e39cf3d522d0000ce4100ce413d3100d03ecb3d390000ca393e00ca393dce4135c92d51] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479, 991, 479, 479, 479, 507, 991, 927, 991, 991, 511, 511, 255, 255, 510, 511, 509]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack10_3.zip asks10_3).drop 30) [0xc92e3100ca4100cc3e39cb3d2d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [991, 991, 1022, 1022]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack10_3.zip asks10_3).drop 31) [0xc9] = true :=
  by decide +kernel

theorem certified10_3 : Tree.Certified (pack10_3.zip asks10_3) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_2
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_66.zip asks9_66).drop 0) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_66.zip asks9_66).drop 1) [0xd16500cc49dc2e2a323500ce36cb353100cd2a00cd2a0000e245000046e245b1add649cd2a323500ce36cd2acb35312d000000d8c949b14ae24500d265db3632ca2d2e0000e245e34ac9493200e245dac9494ad5322eca2d3500ce3600000049d8c949b14ae245ce36ca2d2ecb35312900004900d03d0000add74900e546d749323500000046add749cb3531b10000d03db1cd2a000000add649cd2ab100cd2ad64900e546d649cd2ab1323500004900000049adce36cd2ab1cb35312d00d03d00000049d8c949b14aca2dd03d2e000000e4b146ade3c949d8c949b14a350000ad0000dd46adc949d8c949b14ad03d3129e24542000000d365323600cc490000cf39360000d9e245ad46d43265cc492e2ae035de31df2de12941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [234, 235, 480, 481, 488, 488, 490, 490, 63, 127, 63, 127, 191, 255, 191, 47, 47, 47, 299, 170, 170, 170, 187, 187, 190, 190, 186, 251, 187, 298, 171, 186, 187, 187, 190, 186, 251, 298, 190, 190, 47, 47, 47, 299, 59, 59, 315, 291, 43, 47, 299, 298, 62, 63, 63, 62, 314, 298, 298, 312, 312, 314, 298]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_66.zip asks9_66).drop 2) [0xca2e3229000000c94542cc41322d3500000000c94542cb412e290000c94542cb412d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 127, 255, 127, 251, 254, 255, 127, 251, 251, 251, 254, 239]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_66.zip asks9_66).drop 3) [0xc9] = true :=
  by decide +kernel

private theorem part4 : Tree.checks ((pack9_66.zip asks9_66).drop 4) [0xca3da14200cc3500c93531cd29cb2d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [506, 491, 383, 319, 383]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_66.zip asks9_66).drop 5) [0xca294ac949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_66.zip asks9_66).drop 6) [0xd22e2a323500cb353100000000cf49b10000cf49b1000000a500cf49b141a145cc2a323500cc2acb35312d000000d13632ca2d2e000000b100490000d0b14ac949452e0000b100490000d0b14ac94945ce2e32ca2d35000000b100490000d0b14ac94945ca2d2ecd36cb353129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [239, 255, 239, 239, 255, 507, 251, 255, 251, 251, 255, 251, 255, 251, 251, 255, 507, 491, 491, 507, 506, 254, 254, 254, 382, 255, 254, 254, 254, 507, 491, 506, 506, 506, 507, 491]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_66.zip asks9_66).drop 7) [0xcb294ac949ca4500d035ce31cd2dcc46cf29c949ca4541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [175, 191, 191]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_66.zip asks9_66).drop 8) [0xcb2a323500ca35312d000000ccc949b14a350000ccc949b14a3129d0454200cf35cd3100cf35cd312dce29d04541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [427, 427, 191, 191, 191, 191, 431, 443, 446, 443, 431, 446, 319]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_66.zip asks9_66).drop 9) [0xcb294acd410000cb294a00cc2d00cb4a29c9ada1cd414542ca49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 382, 191, 255, 191, 255, 447]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_66.zip asks9_66).drop 10) [0xcd41460000c946adce2acc294acb45ca49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 127, 255, 255]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_66.zip asks9_66).drop 11) [0xcf2e2a323500ca353100000000990000004900469941cb2a323500cb2aca35312d000000ce3632c92d2e000000990000004900469941320000990000004900469941cd322ec92d35000000990000004900469941cc36c92d2eca353129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 239, 239, 431, 431, 447, 507, 443, 251, 251, 443, 443, 447, 443, 251, 251, 443, 443, 447, 507, 491, 491, 507, 506, 446, 254, 255, 446, 446, 447, 507, 491, 506, 506, 506, 507, 491]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_66.zip asks9_66).drop 12) [0xcf2a2e323500ca353100000000cb2a4ad045323500ca35312d0000ce4a0000d132c92dad45350000cc362eca35312946cd49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 507, 507, 383, 255, 495, 507, 255, 255, 507, 495, 507, 507, 507, 507, 495, 383]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_66.zip asks9_66).drop 13) [0xca4500cb4a29cc2dc949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_66.zip asks9_66).drop 14) [0xc9] = true :=
  by decide +kernel

private theorem part15 : Tree.checks ((pack9_66.zip asks9_66).drop 15) [0xc9] = true :=
  by decide +kernel

private theorem part16 : Tree.checks ((pack9_66.zip asks9_66).drop 16) [0xc9] = true :=
  by decide +kernel

private theorem part17 : Tree.checks ((pack9_66.zip asks9_66).drop 17) [0xc9] = true :=
  by decide +kernel

private theorem part18 : Tree.checks ((pack9_66.zip asks9_66).drop 18) [0xc9] = true :=
  by decide +kernel

private theorem part19 : Tree.checks ((pack9_66.zip asks9_66).drop 19) [0xc9] = true :=
  by decide +kernel

private theorem part20 : Tree.checks ((pack9_66.zip asks9_66).drop 20) [0xc9] = true :=
  by decide +kernel

private theorem part21 : Tree.checks ((pack9_66.zip asks9_66).drop 21) [0xc9] = true :=
  by decide +kernel

private theorem part22 : Tree.checks ((pack9_66.zip asks9_66).drop 22) [0xc9] = true :=
  by decide +kernel

private theorem part23 : Tree.checks ((pack9_66.zip asks9_66).drop 23) [0xc9] = true :=
  by decide +kernel

private theorem part24 : Tree.checks ((pack9_66.zip asks9_66).drop 24) [0xc9] = true :=
  by decide +kernel

private theorem part25 : Tree.checks ((pack9_66.zip asks9_66).drop 25) [0xc9] = true :=
  by decide +kernel

private theorem part26 : Tree.checks ((pack9_66.zip asks9_66).drop 26) [0xc9] = true :=
  by decide +kernel

private theorem part27 : Tree.checks ((pack9_66.zip asks9_66).drop 27) [0xc9] = true :=
  by decide +kernel

private theorem part28 : Tree.checks ((pack9_66.zip asks9_66).drop 28) [0xc9] = true :=
  by decide +kernel

private theorem part29 : Tree.checks ((pack9_66.zip asks9_66).drop 29) [0xc9] = true :=
  by decide +kernel

private theorem part30 : Tree.checks ((pack9_66.zip asks9_66).drop 30) [0xc9] = true :=
  by decide +kernel

private theorem part31 : Tree.checks ((pack9_66.zip asks9_66).drop 31) [0xd33eb17dcf45954200000000d33e7dcf459542000000d0653a00d065d23a367d000000d23a367de44500d33e000000e6c949b14a360000e6c949b14ad2363ad33e7dcf4595422e2900cb2a00e245df9542ca292d0000cb2a2d0000000049dac949b14ae445ca2d2e2900002d000000dac949b14a2e29e345e09542cc65dd3631d4350000d946d7497d00000000e5b14ac9493a0000e5b14ac949d23a367d00e74ac94900d946e74ac94900d946e74ac949d23a367d2e29db2ddc31d645d4354100cd7d00d195cd7d3e00cd7d00cd7dd1953ed8454200cd7d00d195cd7d3e00cd7d00cd7dd1953ed8454200000049e6c949b14acd7d00000049e6c949b14ad195cd7d3ed8452e290000cb2ad84542cd7de13eca292dd531d43500d946d749cd7d00d946d749ce95cd7d3e0000e5b14ac949cd7d0000d946e5b14ac949ce95cd7d3e00d946e74ac949cd7d00d946e74ac949ce95cd7d3e2e29db2dd531d645d4354139de3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [135, 143, 139, 131, 131, 139, 130, 131, 386, 259, 3, 3, 3, 131, 131, 131, 259, 387, 259, 267, 258, 386, 258, 259, 175, 175, 131, 139, 171, 163, 171, 387, 387, 170, 386, 7, 15, 267, 259, 259, 39, 39, 39, 291, 290, 290, 267, 298, 131, 135, 139, 143, 387, 387, 267, 259, 263, 259, 291, 259, 259, 395, 395, 267, 299, 394, 171, 387, 266, 298]) (by decide +kernel))

theorem certified9_66 : Tree.Certified (pack9_66.zip asks9_66) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

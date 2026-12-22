import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_0
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_11.zip asks9_11).drop 0) [0xc9] = true :=
  by decide +kernel

private theorem part1 : Tree.checks ((pack9_11.zip asks9_11).drop 1) [0xcc2a494136d83a3dd139000000cf2e00d4d345464941d83a3dd236d13931d6350000d032cb3136d6350000000049d4d345469941000000000049d4d34546997d41d032cb3136d635d83a3dd139cd2a2d000000d77d3a31ca2d0000d73a7dd932d2313600d34500ce2e0000d446d5b14ad345c94931ca2d410000d3457d0000d5b14ad345c9490000d446d5b14ad345c9497d41d932d23136d83a3dd139d63529] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [239, 207, 199, 207, 399, 391, 239, 207, 451, 399, 399, 399, 399, 399, 423, 206, 207, 398, 454, 398, 206, 207, 398, 398, 430, 430, 206, 460, 398, 430, 456, 456, 394, 451, 426]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_11.zip asks9_11).drop 2) [0xce3a3dcb39cd3500cb3900cc36cb3931cd35000000ce3acb393d4100000035ce3acb393d45ca2a2dc92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [462, 462, 446, 222, 190, 191, 494, 490, 223, 191]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_11.zip asks9_11).drop 3) [0xcb3a3dc939ca35] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 447]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_11.zip asks9_11).drop 4) [0xce7d3a460000d0323600cf3dce7d3a2900c93200c932ce7d3a2dca390000ce7dcf3d3aca39cb3631cd35cc49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [463, 463, 455, 463, 455, 463, 463, 451, 459, 127]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_11.zip asks9_11).drop 5) [0xcc36310000ce7d3acb3900cb39cc36312900cb3900ca32cb39c931362dcd35] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 495, 463, 495, 494, 506]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_11.zip asks9_11).drop 6) [0xd036310000d37d3acf3900cf39d036312900cf3900cc32cf39c931362dd2350000cf392d00d03631d23500cd4500d545a5ad00cf39d23500d036d235cb2ecead31ca2d2ad4294ad149] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [236, 233, 127, 127, 238, 238, 249, 239, 239, 239, 207, 239, 238, 249]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_11.zip asks9_11).drop 7) [0xcc36310000cb39c93136ca2a2d00cb3900ce32cb39cc313629cd35] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 494, 494, 494, 506]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_11.zip asks9_11).drop 8) [0xca2e31c92d2acc294acb49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [253, 253, 255, 255]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_11.zip asks9_11).drop 9) [0xc92a2d0000b1004929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 510, 510]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_11.zip asks9_11).drop 10) [0xca294ac949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_11.zip asks9_11).drop 11) [0xc92a2d0000b1004929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 510, 510]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_11.zip asks9_11).drop 12) [0xc9] = true :=
  by decide +kernel

private theorem part13 : Tree.checks ((pack9_11.zip asks9_11).drop 13) [0xcf7d3acc390000cf7d3acc39cd3631ce350000cf7d3acc390000cf3a7dcb32cc39c93136ce35ca2a2d0000d03dcf7d3acc390000cf3a7dd132cc39cd3136ce3529] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [463, 455, 463, 463, 463, 455, 462, 463, 462, 463, 451, 459]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_11.zip asks9_11).drop 14) [0xca2a2dc92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [510, 510, 255]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_11.zip asks9_11).drop 15) [0xce7d3a290000c932ce7d3a2dca390000ce7d3aca39cb3631cd35cc49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [463, 495, 463, 463, 455, 463, 489]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_11.zip asks9_11).drop 16) [0xca3900cb3631290000ca39c931362dcc35] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 495, 495, 510]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_11.zip asks9_11).drop 17) [0xcd3900ce3631290000cd39c931362dd035000000a5ad00d03500cb2eccad31ca2d2ad1294acf49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [252, 249, 127, 127, 254, 239, 239, 239, 239, 254]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_11.zip asks9_11).drop 18) [0xc92a2d0000ca39cb313629cc35] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 510, 510]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_11.zip asks9_11).drop 19) [0xca294ac949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_11.zip asks9_11).drop 20) [0xc9] = true :=
  by decide +kernel

private theorem part21 : Tree.checks ((pack9_11.zip asks9_11).drop 21) [0xc9] = true :=
  by decide +kernel

private theorem part22 : Tree.checks ((pack9_11.zip asks9_11).drop 22) [0xc9] = true :=
  by decide +kernel

private theorem part23 : Tree.checks ((pack9_11.zip asks9_11).drop 23) [0xc9] = true :=
  by decide +kernel

private theorem part24 : Tree.checks ((pack9_11.zip asks9_11).drop 24) [0xc9] = true :=
  by decide +kernel

private theorem part25 : Tree.checks ((pack9_11.zip asks9_11).drop 25) [0xc9] = true :=
  by decide +kernel

private theorem part26 : Tree.checks ((pack9_11.zip asks9_11).drop 26) [0xc9] = true :=
  by decide +kernel

private theorem part27 : Tree.checks ((pack9_11.zip asks9_11).drop 27) [0xc9] = true :=
  by decide +kernel

private theorem part28 : Tree.checks ((pack9_11.zip asks9_11).drop 28) [0xc9] = true :=
  by decide +kernel

private theorem part29 : Tree.checks ((pack9_11.zip asks9_11).drop 29) [0xc9] = true :=
  by decide +kernel

private theorem part30 : Tree.checks ((pack9_11.zip asks9_11).drop 30) [0xc9] = true :=
  by decide +kernel

private theorem part31 : Tree.checks ((pack9_11.zip asks9_11).drop 31) [0xc9] = true :=
  by decide +kernel

theorem certified9_11 : Tree.Certified (pack9_11.zip asks9_11) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

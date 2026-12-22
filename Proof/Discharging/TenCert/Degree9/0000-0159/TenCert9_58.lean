import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_1
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_58.zip asks9_58).drop 0) [0xc92a2d00000000000000cd95893e39410000cc8900cf8aca8939950000ce96cb958900000000d1a245d0a196cb958aca8939413d423a29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447, 383, 495, 383, 495, 447, 447, 383, 383, 495, 447, 495, 383, 383, 495, 510, 507]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_58.zip asks9_58).drop 1) [0xca2a414500000000ce8939d03d4145492d000000cc4146c9494a00000000cb7d3d8900000000cd9942d0418a3dcf89394ac94945293a] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447, 495, 495, 479, 495, 495, 255, 255, 255, 255, 495, 495, 255, 255, 255, 255, 255, 507, 479]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_58.zip asks9_58).drop 2) [0xc9] = true :=
  by decide +kernel

private theorem part3 : Tree.checks ((pack9_58.zip asks9_58).drop 3) [0xca3dcb454200000049ce46cb45c92a2d00ce46cd4acb45cc492941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 254, 255, 506, 319, 319]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_58.zip asks9_58).drop 4) [0xc941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_58.zip asks9_58).drop 5) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_58.zip asks9_58).drop 6) [0xc9] = true :=
  by decide +kernel

private theorem part7 : Tree.checks ((pack9_58.zip asks9_58).drop 7) [0x810039cd2a2d000000ce2eca2dc9493a81cb3929423d00cf3ecc3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [343, 483, 495, 487, 486, 486, 487, 498, 375, 343]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_58.zip asks9_58).drop 8) [0x81ce393e0000008100392d00000000cd2eca2dcc413a81cb394a290000008100392dc929493d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [231, 231, 239, 243, 483, 495, 487, 247, 231, 231, 239, 243, 423, 431, 407]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_58.zip asks9_58).drop 9) [0xcc2a2d00000000b100490000a5000000a5c9494ab145398129000000ce413a81cd393e0000cc2a2d0000a10041000000ad0000adcb41a142452900000000a10041000000ad0000adcb41a14245cc2a2d00000000b1004942a1cb4100000049000041ad00000049d0a5b10000cfb14ac949adcb41a14245293a81ca393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [103, 111, 103, 103, 111, 359, 359, 103, 103, 359, 103, 103, 111, 367, 359, 358, 358, 358, 358, 359, 358, 358, 359, 482, 487, 359, 359, 359, 359, 367, 359, 359, 367, 486, 483, 391, 431, 423, 151, 151, 159, 151, 151, 151, 151, 159, 391, 391, 406, 403]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_58.zip asks9_58).drop 10) [0x81393e4a2900c92949cc45ca41cb3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [183, 167, 167, 183, 159, 191, 183]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_58.zip asks9_58).drop 11) [0x81393d00ce4500000081393d41000000cd3e95420000810000cb95d145420000cb95d1454281393d0000000081393ece4500008100d046cf49ce4500d046cf49ce4581393dca2a412d000000cd42953e0000810000cb95d145420000cb95d1454281393d0000008100cc9500cc9581393e00008100d24ac94900d24ac94981393dce454129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [231, 231, 423, 423, 391, 391, 423, 431, 407, 295, 295, 295, 295, 423, 423, 311, 279, 407, 231, 231, 486, 486, 422, 422, 438, 407, 295, 295, 295, 295, 423, 423, 407, 279, 311, 482, 482, 482, 434, 482, 482, 419, 434]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_58.zip asks9_58).drop 12) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_58.zip asks9_58).drop 13) [0xd34146cb45ad4a000000d2a1410000d0a142ce414546490000000000000081393da142000000cf393dd0a142450000000081393dd2a1ce4541460000000000000081393d42a10000000081393dd2a141000000cf393dd0a142ce414546492d0000ce45410000008139000000008139ce454641000081cc39cd41953e0000810000000000d4ca9596c949464aa1cf45420000d14ac94946ce45410000000000d4ca9596c949464aa1cf45420000d14ac94946ce454181393d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [231, 359, 367, 359, 239, 423, 423, 231, 359, 367, 359, 239, 423, 423, 487, 487, 423, 431, 455, 455, 407, 383, 455, 455, 407, 407, 407, 175, 183, 311, 231, 231, 175, 183, 231, 231, 175, 183, 63, 191, 247, 231, 231, 175, 183, 175, 183, 319, 231, 231, 175, 183, 191, 127, 247, 243, 311, 243, 243, 247, 243, 247, 498, 498]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_58.zip asks9_58).drop 14) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_58.zip asks9_58).drop 15) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_58.zip asks9_58).drop 16) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_58.zip asks9_58).drop 17) [0xcdad41462d000000ccadce41464a2900000000cbad41462dc9294900cf4100cf414900ca2acf410000810000003e8139cf41492d00000000d042003d3a8100003dd0420000003dd0423e8139c9494acf412945] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [423, 431, 439, 423, 431, 487, 431, 495, 487, 247, 231, 191, 231, 231, 239, 247, 243, 243, 119, 247, 127, 243, 119, 119, 247, 119, 247, 127, 243]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_58.zip asks9_58).drop 18) [0xc92a2d0000810000000000459941003e813929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [487, 439, 439, 447, 439, 487, 487, 495, 502, 499]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_58.zip asks9_58).drop 19) [0xc9] = true :=
  by decide +kernel

private theorem part20 : Tree.checks ((pack9_58.zip asks9_58).drop 20) [0xca2a2d000000cc89cd453e42290000ca2a2d00d046ce49cd452900d0cd4546ce4900ce49d046cd45ca2a2d00cf4ad046cd45ce49293e410000ca2acb422d000045cf4ace49cb4229c9413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [87, 95, 342, 466, 255, 246, 243, 215, 470, 467, 279, 343, 343, 342, 339]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_58.zip asks9_58).drop 21) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_58.zip asks9_58).drop 22) [0xceadcc4500000000caa1cb89a22dc929aecc4549463e4100000000cfad424a46cc450000d042c92946cc4549cd413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [215, 127, 343, 343, 95, 127, 407, 223, 467, 351, 343, 351, 471, 471]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_58.zip asks9_58).drop 23) [0xca2a2d000000cc4a46b1cb45c949293d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [247, 255, 247, 502, 499, 351, 351]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_58.zip asks9_58).drop 24) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_58.zip asks9_58).drop 25) [0xc92a2d0000a10000ad0000ada14529413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [375, 375, 375, 375, 375, 375, 502, 499, 471, 471]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_58.zip asks9_58).drop 26) [0xce4a29953d0000ca2a2d0000cc42cd3d4a294500c9290000cc42cd3d2dc92945493ecb41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [159, 243, 247, 407, 247, 247, 243, 255, 247, 95, 183, 415]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_58.zip asks9_58).drop 27) [0xca2a2d00000000cd45cb3d95423e0000ce4acc45c9493e4129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 479, 439, 375, 375, 447, 502, 499]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_58.zip asks9_58).drop 28) [0x49ce4542953d0000cda100cda14946cc45412d0000000000cba146ce4542953d0000000000ca39894ac9493dcda146cc4541293e] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 439, 255, 439, 375, 439, 383, 439, 471, 471, 247, 247, 127, 247, 247, 439, 471, 471, 499, 479]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_58.zip asks9_58).drop 29) [0xc9] = true :=
  by decide +kernel

private theorem part30 : Tree.checks ((pack9_58.zip asks9_58).drop 30) [0xca45420000c92a2d00cc4aca45cb492941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [247, 502, 499, 439, 319]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_58.zip asks9_58).drop 31) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [487]) (by decide +kernel))

theorem certified9_58 : Tree.Certified (pack9_58.zip asks9_58) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

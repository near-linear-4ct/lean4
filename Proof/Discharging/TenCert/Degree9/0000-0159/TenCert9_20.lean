import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_0
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_20.zip asks9_20).drop 0) [0xcb2a2d00ca2d0000004500cc45cdb14ac949413129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 447, 503, 510, 510]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_20.zip asks9_20).drop 1) [0xc9322d0000ca45cb294a31cc49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 503, 503]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_20.zip asks9_20).drop 2) [0xc9] = true :=
  by decide +kernel

private theorem part3 : Tree.checks ((pack9_20.zip asks9_20).drop 3) [0xd1454200d24941367d000000d249d145420000d4d145ad46d249417dd0323500000000ce2eadd249367dcb3500004900d646d249b1d145420000d4d145ad46ce2ed24900ce2ed24900000045d4d145ad46ce2ed249367dcb354131000000004500000045b1d249ad357dcf32ca31cc2a0000d546add24900d249d646cc2ab1d14542000049d446d145000049d446d145350000d249d446d145360000b1d249d446d145357dcf32ca31cc2a412d000000cd2e367d00000045d34ad249cd2ed0327d35c92d000045d34ad2490000d145d34ad249367dcb35310000d546add3d249d3d249b14ad1454200d34ad145d249cd2e00cd2e00d446d34ad145d249cd2e367d00d446d34ad145d24900d446d34ad145d249cd2ed0327d35c92d00d446d34ad145d24900d446d34ad145d24900d446d34ad145d249367dcb35314129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 239, 239, 223, 239, 223, 451, 195, 191, 159, 15, 271, 15, 47, 19, 23, 263, 259, 271, 263, 214, 215, 198, 454, 198, 199, 198, 199, 158, 159, 191, 22, 22, 22, 22, 22, 262, 262, 204, 204, 204, 460, 204, 205, 158, 158, 158, 268, 15, 271, 270, 208, 209, 400, 274, 450, 448, 386, 259, 451, 450]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_20.zip asks9_20).drop 4) [0x7d00352931000000ca42c94149452d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [63, 223, 223, 207, 207, 239, 222, 215]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_20.zip asks9_20).drop 5) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_20.zip asks9_20).drop 6) [0xc9] = true :=
  by decide +kernel

private theorem part7 : Tree.checks ((pack9_20.zip asks9_20).drop 7) [0x7d0035293100d032cb312dd2a13d42000000007d0035293100d032cb312d0000003235000000ce2e367d00000045d64ac949ce2ed1327d3529000000cf2e00d5b1d34549367dcc35000045d64ac949000000a1d445d64ac949367dcc3529310000350000cd2aca2936000049000000a146d549b1d445cd2aca29357dd032cb312d3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [246, 246, 247, 246, 246, 486, 495, 487, 487, 239, 239, 495, 239, 239, 238, 492, 495, 494, 243, 243, 487, 483, 495, 487, 486, 498, 498, 343, 335, 335, 367, 350, 343, 311, 303, 303, 367, 318, 311, 351, 319]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_20.zip asks9_20).drop 8) [0xcfad31cc2d2a00007d0000cd2e00327d35ca2d0000d0367dcb3531294a0000ce322d00007d003531c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [239, 239, 495, 247, 247, 495, 495, 487, 499, 495, 487, 495, 254, 247, 255, 255]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_20.zip asks9_20).drop 9) [0x3235000000ce2e367d000000b10049000000a50000a5c949b14a45ce2ed1327d3529000000cf2e0000cf2e002ab100000000d5ae41d3ada1002a00cf2e002aa5b14549367dcc350000b10049000000a50000a5c949b14a450000000000d846a54ab1c94900000049000049a5000000d6ae41d4ada1000000ad41d7a1a5c949b14a45367dcc3529310000350000cd2aca2936000000000000d2a14146a549b1000000000000ad41a549b1000000a50000d5aed2a5d3ad49b141a145cd2aca29357dd032cb312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [374, 246, 246, 246, 374, 374, 374, 374, 119, 247, 246, 374, 374, 246, 246, 246, 246, 486, 495, 487, 487, 111, 111, 111, 111, 127, 127, 239, 239, 239, 239, 239, 239, 239, 255, 239, 495, 239, 239, 239, 239, 239, 239, 239, 239, 238, 492, 238, 366, 367, 111, 238, 238, 492, 239, 492, 495, 494, 243, 243, 243, 243, 247, 243, 243, 247, 487, 483, 495, 487, 486, 498, 498]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_20.zip asks9_20).drop 10) [0xcd2acb294acc49c945ca41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 191]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_20.zip asks9_20).drop 11) [0xcd2a2d00ca2d00007d00353129000000007d0035b131000000000049ad95b1cd2a2d00ca2d00007d0035310000d2c949b14aca2d00000000d2c949b14a367dcc35319529cf454200d049000000d146d049367dcc3531000000d146d049357dce32cb31cd2a2d00d34ac949ca2d00d34ac9490000d34ac949367dcc353129cf4541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [175, 431, 239, 183, 183, 422, 422, 175, 431, 430, 436, 175, 191, 431, 431, 183, 191, 303, 303, 431, 311, 190, 190, 190, 318, 191, 430, 430, 431, 191, 438, 303, 303, 431, 311, 318, 318]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_20.zip asks9_20).drop 12) [0xc9293100cb32ca312d494541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 510, 503, 255, 255, 447]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_20.zip asks9_20).drop 13) [0x323500007d000000d04146cf457dcd323549000000cb2e367d0000d041cf45cb2ecd327d35290000000000cead4a00c92949a146d041cf4542cc322d00d041cf4500d041cf454900000000d129464ad041cf4500000000c92942a146d041cf4549367dca3531] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [175, 319, 191, 127, 175, 127, 127, 495, 431, 431, 183, 311, 127, 439, 319, 439, 435, 487, 483, 495, 487, 183, 127, 487, 483, 487, 485, 497, 497]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_20.zip asks9_20).drop 14) [0x7d0035293100ca32c9312d42] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 495, 495, 495, 510, 503, 383]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_20.zip asks9_20).drop 15) [0xcd4500cd45ce4a290000cb2ac9294acd45cc322d0000ce294acd4500000000d04146ce294acd45367dca3531cf49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [239, 127, 239, 495, 239, 239, 247, 247, 247, 245]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_20.zip asks9_20).drop 16) [0x7d0035310000990000004900469941cb2a2d00007d0000cc2e00327d35c92d00000000990000004900469941367dca353129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 239, 239, 431, 431, 447, 495, 495, 487, 499, 495, 487, 495, 446, 254, 255, 446, 446, 447, 494, 494, 495, 502]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_20.zip asks9_20).drop 17) [0xc9322d00007d003531] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 495, 503, 503]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_20.zip asks9_20).drop 18) [0xc9322d00007d003531ca49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 495, 503, 503]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_20.zip asks9_20).drop 19) [0xc9] = true :=
  by decide +kernel

private theorem part20 : Tree.checks ((pack9_20.zip asks9_20).drop 20) [0xd1454200d24941367d000000d249d145420000d4d145ad46d249417dd0323500000000ce2eadd249367dcb3500004900d646d249b1d145420000d4d145ad46ce2ed24900ce2ed24900000045d4d145ad46ce2ed249367dcb354131000000004500000045b1d249ad357dcf32ca31cc2a0000d546add24900d249d646cc2ab1d14542000049d446d145000049d446d145350000d249d446d145360000b1d249d446d145357dcf32ca31cc2a412d000000cd2e367d00000045d34ad249cd2ed0327d35c92d000045d34ad2490000d145d34ad249367dcb35310000d546add3d249d3d249b14ad1454200d34ad145d249cd2e00cd2e00d446d34ad145d249cd2e367d00d446d34ad145d24900d446d34ad145d249cd2ed0327d35c92d00d446d34ad145d24900d446d34ad145d24900d446d34ad145d249367dcb35314129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 255, 255, 255, 483, 227, 255, 191, 47, 303, 47, 111, 51, 55, 295, 291, 303, 295, 246, 247, 230, 486, 230, 231, 230, 231, 190, 191, 255, 54, 54, 54, 54, 54, 294, 294, 236, 236, 236, 492, 236, 237, 190, 190, 190, 300, 47, 303, 302, 240, 241, 432, 306, 482, 480, 418, 291, 483, 482]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_20.zip asks9_20).drop 21) [0x7d00352931000000ca42c94149452d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 255, 255, 239, 239, 495, 254, 247]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_20.zip asks9_20).drop 22) [0xc9] = true :=
  by decide +kernel

private theorem part23 : Tree.checks ((pack9_20.zip asks9_20).drop 23) [0x7d0035293100d03d2da142000000007d0000ce2e00327d353d2900007d0035000000000045d14ac9493d367dcc35293100cf32cb31000000cd2aca29357dcf32cb313d2d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [502, 487, 487, 375, 239, 239, 367, 495, 495, 494, 494, 495, 487, 499, 495, 487, 495, 375, 502, 383, 367, 367, 495, 382, 375, 319, 383]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_20.zip asks9_20).drop 24) [0xca2d00007d003531294a00c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 495, 495, 495, 503, 255, 255]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_20.zip asks9_20).drop 25) [0x7d0000ce2e00327d352900007d003500000000b10049000000a50000a5c949b14a45367dcc352931000000cd2aca29357dcf32cb312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [502, 487, 487, 239, 239, 239, 239, 255, 239, 239, 255, 495, 495, 494, 494, 495, 487, 499, 495, 487, 495, 502]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_20.zip asks9_20).drop 26) [0xcb294acc49c945ca41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 191]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_20.zip asks9_20).drop 27) [0xcd2a2d0000ca2d00007d0035319529cf45420000007d00353100ce32cb31cd2a2d00d04ac949ca2d000000d04ac949367dcc353129cf4541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 495, 431, 191, 438, 430, 430, 431, 438, 431, 431, 431, 439, 319, 446, 446, 319]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_20.zip asks9_20).drop 28) [0x32354900007d0000ca2e00327d35290000cd41cc4542cb322d000000cd41cc4500cd41cc4549367dc93531] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 431, 495, 495, 439, 447, 487, 499, 495, 487, 495, 487, 499, 499, 501]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_20.zip asks9_20).drop 29) [0xcd4500cd45ce4a290000cb2ac9294acd45cc322d0000ce294acd4500000000d04146ce294acd45367dca3531cf49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [239, 127, 239, 495, 239, 239, 247, 247, 247, 245]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_20.zip asks9_20).drop 30) [0x7d0035310000990000004900469941cb2a2d00007d0000cc2e00327d35c92d00000000990000004900469941367dca353129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 239, 239, 431, 431, 447, 495, 495, 487, 499, 495, 487, 495, 446, 254, 255, 446, 446, 447, 494, 494, 495, 502]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_20.zip asks9_20).drop 31) [0xc9322d00007d003531] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 495, 503, 503]) (by decide +kernel))

theorem certified9_20 : Tree.Certified (pack9_20.zip asks9_20) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_1
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_54.zip asks9_54).drop 0) [0xc9] = true :=
  by decide +kernel

private theorem part1 : Tree.checks ((pack9_54.zip asks9_54).drop 1) [0x45cf4ac9493171ce2e29000000cd2aca293271cb312d423d0000ce2e2900007100312dcc3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [375, 375, 503, 379, 379, 502, 503, 503, 251, 251, 499, 499, 506, 383, 351]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_54.zip asks9_54).drop 2) [0x7100312d000000cd39ce413e0000000045cf423171cc2eca2dcb413d4a290000007100312dc92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [247, 247, 503, 251, 379, 379, 499, 499, 415, 415, 255, 247, 247, 503, 251]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_54.zip asks9_54).drop 3) [0xd1413e000071000000cd2a49002e71313d0000d039d1413e000031000000a10041000000ad0000adcc41a142453200000000b1004942a1cc4100000049000041ad00000049d3a5b10000d2b14ac949adcc41a1424531713dcf2e290000d1413e00ce2aca293d000000d039d1413e0000a10041000000ad0000adcc41a14245ce2aca293d3271cb312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [374, 374, 374, 374, 375, 374, 374, 375, 407, 407, 503, 502, 471, 439, 123, 127, 123, 123, 127, 379, 379, 123, 123, 379, 123, 123, 127, 383, 379, 371, 371, 371, 371, 375, 371, 371, 375, 503, 499, 499, 411, 411, 498, 504, 504, 499, 498, 499, 474, 411]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_54.zip asks9_54).drop 4) [0xcc41ce4500cc41ce45490000cd3d4ac949cc41ce45cb2e29000049ce45cc4100ce45cc4100cd3d00cd3d49ce45cc413271ca312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [183, 183, 439, 183, 183, 187, 191, 187, 187]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_54.zip asks9_54).drop 5) [0xd545423d0000002e31d24941000000d03e954200cc2a00cc2ace95d545423d0000000000d346d249393dd1453271cb31cc2a412d000000d03e95420000cd2eca2d390000d4c949b14ace95d545423d0000d64ac949cf953e00d346d64ac9493dd1454129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 191, 415, 63, 127, 315, 319, 415, 287, 319, 247, 438, 438, 503, 502, 318, 318, 415, 287, 319, 498, 504, 504, 442, 315, 442]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_54.zip asks9_54).drop 6) [0x2e31000000d3a1410000d1a142d04145464900000000000000cfa14542ce41953e000000000000d5cd953996c949464aa10000d4a24ac949d1a145420000d24ac94946d045413d3171cc2e290000000000000000ca294a46a13d000000cfa1953e000000ca294ad1a1963d454200000000ca293dd3a14a46d045410000000000c9293d42a10000c9293dd3a14146000000c9293dd1a142d04145493271cb312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [247, 439, 319, 247, 439, 247, 439, 319, 191, 247, 247, 439, 247, 127, 247, 255, 383, 439, 351, 319, 247, 255, 127, 191, 439, 319, 503, 503, 251, 379, 443, 255, 443, 383, 379, 255, 443, 443, 443, 443, 447, 475, 475, 499, 499, 251, 319, 251, 251, 255, 499, 505, 505]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_54.zip asks9_54).drop 7) [0xce41450000ce414549000000cdc949ad464a000000cf3171c9494ace4145cc2e2900000000ca294a00c929490000ca294a00c92949ce41453271cb312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [247, 247, 255, 247, 247, 255, 503, 503, 499, 499, 255, 379, 379, 255, 251, 251, 251, 251]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_54.zip asks9_54).drop 8) [0xca2a2d00cb2ec92d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 510, 507]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_54.zip asks9_54).drop 9) [0xc9] = true :=
  by decide +kernel

private theorem part10 : Tree.checks ((pack9_54.zip asks9_54).drop 10) [0xcc2a2d000000cf89d0453e42290000cc2a2d00cd2ec92d290000002e31d1490000000049d346d0453271ca31cc2a2d00d24ad346d045d149293e410000cc2ace422d00cd2ec92dce4229cb413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [347, 350, 474, 255, 246, 247, 503, 502, 498, 504, 504, 475, 478, 475, 287, 351, 351, 350, 347]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_54.zip asks9_54).drop 11) [0xc92e2900007100312d463e410000c92e2900007100312dca413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [471, 471, 503, 475, 475, 471, 471, 503, 475, 475, 383, 479, 479]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_54.zip asks9_54).drop 12) [0xc92e2900007100312d3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 503, 507, 507, 383, 383]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_54.zip asks9_54).drop 13) [0xc92e2900007100312d413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 503, 507, 507, 479, 479]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_54.zip asks9_54).drop 14) [0xcb41450000cb414549000000490000cc42cd3d4a453ecb41ca2e2900000000004900cc42cd3d453ecb413271c9312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [415, 247, 247, 447, 503, 503, 415, 255, 251, 251, 447, 251, 251, 251, 251]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_54.zip asks9_54).drop 15) [0xca2a2d00000000cd45cb3d95423e0000ce4acc45c9493e4129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 479, 447, 383, 383, 447, 510, 507]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_54.zip asks9_54).drop 16) [0xc92e2900007100312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 503, 507, 507]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_54.zip asks9_54).drop 17) [0xc9] = true :=
  by decide +kernel

private theorem part18 : Tree.checks ((pack9_54.zip asks9_54).drop 18) [0xcb2a2d000000cc2ec92d3d8d290000ce458dcd3d4200008d003d000000007100313e8dca3dcb2a2d00cc2ec92d0000d04ad146cf49ce453e8dca3d2941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 479, 475, 470, 470, 471, 479, 478, 474, 474, 475, 287, 351, 315, 287, 287, 318, 315]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_54.zip asks9_54).drop 19) [0xc92e2900007100312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 503, 507, 507]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_54.zip asks9_54).drop 20) [0xca4245c941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_54.zip asks9_54).drop 21) [0xc94541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_54.zip asks9_54).drop 22) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_54.zip asks9_54).drop 23) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_54.zip asks9_54).drop 24) [0xca2a2d00cd4a290000cc39cb3d2dc92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [175, 243, 247, 247, 243]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_54.zip asks9_54).drop 25) [0xc92a2d0000b1004929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [119, 119, 127, 374, 371]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_54.zip asks9_54).drop 26) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_54.zip asks9_54).drop 27) [0xca4a2900c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [247, 255, 247]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_54.zip asks9_54).drop 28) [0xc92a2d0000b1004929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [247, 247, 255, 502, 499]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_54.zip asks9_54).drop 29) [0xc9] = true :=
  by decide +kernel

private theorem part30 : Tree.checks ((pack9_54.zip asks9_54).drop 30) [0xd53eb195e1454200000000add949b1d6454200e2490000d02eade249cc3531000000004aadd949b1d495d645423e3900d23a0000d23ab1d395e04542cd393d00da46d849d74500da46d849d64500dad6454600dad64546d02ecc3531d8493e3900da46d849d23acd39d7453d410000cb3135ce2a000000d13a35b1ce2a000000cb3135d53eb1ce2a95e1454200cb31ce2a0000000049ad00d949000046d949ad95b1ce2ad645420000d94900004ad949adb1d645cb31ce2a00004900d949000000464ad949adb1ce2ad495d645423e39df3ddd412d000000000045dbc9494a3a953e0000cf2eca2d31d13a350000d13a3500000000dbc949b14a31d13a35d53e95e14542dc41000045dbc9494acc350000ad000049dbc949b1dbc949dbc949b1954ad6454200d4950000d49500cc35d495b146addbc949dbc949b14ad6453edc4139de3d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [55, 55, 183, 55, 55, 55, 183, 191, 55, 183, 135, 143, 391, 391, 263, 263, 291, 295, 39, 55, 295, 263, 279, 54, 54, 54, 54, 54, 54, 54, 55, 55, 54, 182, 183, 183, 54, 54, 54, 182, 310, 422, 391, 166, 263, 263, 39, 294, 294, 162, 240, 240, 178, 162, 290, 51, 290, 50, 51, 51, 50, 304, 51, 304, 178, 183, 179, 306, 418, 163, 290, 290]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_54.zip asks9_54).drop 31) [0xcc2e290000cd9542d0412d3e3900d129d22d3d00000000ce42cf413e390000ca3942cf413d4500d0410000d0413e0000ce423ed0414539d23dcb2a2dc92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [310, 438, 183, 183, 422, 434, 307, 307, 434, 482, 242, 243, 119, 63, 243, 243, 183, 231]) (by decide +kernel))

theorem certified9_54 : Tree.Certified (pack9_54.zip asks9_54) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

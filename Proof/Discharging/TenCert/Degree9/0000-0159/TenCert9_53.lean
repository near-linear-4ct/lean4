import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_1
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_53.zip asks9_53).drop 0) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_53.zip asks9_53).drop 1) [0xc9] = true :=
  by decide +kernel

private theorem part2 : Tree.checks ((pack9_53.zip asks9_53).drop 2) [0x45cf4ac9493171ce2e29000000cd2aca293271cb312d423d0000ce2e2900007100312dcc3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [359, 359, 375, 363, 363, 486, 503, 487, 235, 235, 483, 483, 490, 367, 335]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_53.zip asks9_53).drop 3) [0x7100312d000000cd39ce413e0000000045cf423171cc2eca2dcb413d4a290000007100312dc92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [231, 231, 247, 235, 363, 363, 483, 483, 399, 399, 239, 231, 231, 247, 235]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_53.zip asks9_53).drop 4) [0xd1413e000071000000cd2a49002e71313d0000d039d1413e000031000000a10041000000ad0000adcc41a142453200000000b1004942a1cc4100000049000041ad00000049d3a5b10000d2b14ac949adcc41a1424531713dcf2e290000d1413e00ce2aca293d000000d039d1413e0000a10041000000ad0000adcc41a14245ce2aca293d3271cb312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [358, 358, 358, 358, 359, 358, 358, 359, 391, 391, 487, 486, 455, 407, 107, 111, 107, 107, 111, 363, 363, 107, 107, 363, 107, 107, 111, 367, 363, 355, 355, 355, 355, 359, 355, 355, 359, 487, 483, 483, 395, 395, 482, 488, 488, 483, 482, 483, 458, 395]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_53.zip asks9_53).drop 5) [0xcf3dce41d04500cf3dce41d0454900000000cd39953ecf3d4ac949ce41d045cc2e2900cf3d00cf3d49d045ce41000049d045ce410000ca294acf3d00c929cf3d49d045ce413271cb312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [183, 183, 191, 183, 183, 183, 183, 175, 31, 159, 187, 187, 187]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_53.zip asks9_53).drop 6) [0xd23e9542000000cf9539d745423d0000710000d5d3454671ce2e31d4494100cc2a00d74500d745d23e9542000000710031cc2a3900cf95000000710031b1cc2acf9539d745423d000000d546d449393dd34500000000d095393e0000d546d449393dd3453271cb31cc2a412d000000d195393e00d74500d745d23e95420000cf95d745420000000045d6c9494a3171cd2eca2d00000049d6c949b14acf95d74542393d00d84ac94900d09500d84ac949d095393e00d84ac94900d546d84ac949393dd3454129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 175, 159, 399, 191, 63, 63, 63, 59, 63, 307, 307, 303, 303, 415, 287, 287, 319, 319, 246, 422, 406, 423, 407, 502, 247, 423, 438, 310, 310, 311, 63, 303, 310, 310, 311, 303, 415, 287, 318, 249, 497, 496, 497, 314, 427, 314, 411, 283, 315]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_53.zip asks9_53).drop 7) [0xc92e2900007100312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 503, 507, 507]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_53.zip asks9_53).drop 8) [0x710000000000db4146d245ad4a71cf2e3100000000000000710000cc2a002e7131393d42a1000000dda2393ddaa141000000d7393dd8a142d641454649000031000000000000d5a14542d441953e000000000000dcd09596c949464aa13900d739d8a145420000d94ac94946d645413d320000d64541000000d8a142450000daa1d64546410000d33900d339d5a14542d441953e000045000000490000004900dcd09596c949464aa13900d739d8a1454200004900daa1d94ac94946d645413d3171ce2e29000000000000ca294a46a13d000000d5a1953e000000ca294ad8a1963d454200000000ca293ddaa14a46d645410000000000c9293d42a10000c9293ddaa14146000000d7393dd8a142d641454900000000000000d5a146953e4a00000000cd2aca294a46a13d00000000d2ad4ad5a1953e000000cd2aca294ad8a1963d45420000daa10000d43e9500cd2aca293ddaa14a46d6454100004100000000d5953e0000deaed1ad39c9293d42a100c9290000dda239c9293ddaa1414600000000d339953e00d7393dd8a142d64145493271cb312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [423, 431, 407, 415, 311, 247, 175, 183, 119, 175, 407, 415, 311, 183, 119, 119, 247, 415, 287, 247, 119, 247, 247, 375, 311, 191, 343, 287, 247, 247, 119, 183, 191, 127, 287, 319, 127, 311, 503, 439, 439, 375, 247, 439, 247, 439, 375, 247, 247, 247, 439, 247, 247, 247, 247, 375, 439, 375, 375, 247, 247, 247, 247, 439, 375, 251, 123, 123, 427, 379, 123, 123, 251, 187, 187, 427, 315, 315, 431, 431, 443, 411, 383, 411, 319, 411, 411, 411, 243, 371, 423, 375, 371, 247, 435, 423, 435, 435, 435, 439, 467, 467, 503, 499, 499, 175, 187, 315, 251, 175, 187, 243, 249, 247, 243, 247, 175, 187, 63, 191, 251, 249, 251, 504, 504, 499, 497, 499]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_53.zip asks9_53).drop 9) [0xc92e2900007100312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 503, 507, 507]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_53.zip asks9_53).drop 10) [0xcb2eca2d4a2900c92949393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 507, 255, 255, 447, 447]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_53.zip asks9_53).drop 11) [0xc92e2900007100312d393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 503, 507, 507, 447, 447]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_53.zip asks9_53).drop 12) [0xd04aad460000002e31d34145000000cead414600007100d47131d34145490000004900d141c949cfc949ad464a00000031000000d5423ed23d32d43171c9494ad34145cd2e290000ca294a00c929490000ca294a00c92949d34145000000cc2aca294a000000cead4146c929490000cc2aca294a0000d5423ed23dc92949d341453271cb312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [183, 191, 247, 247, 119, 247, 127, 247, 247, 503, 247, 247, 247, 247, 247, 247, 435, 439, 503, 499, 499, 251, 123, 123, 123, 251, 247, 243, 247, 123, 251, 127, 243, 249, 249, 251, 123, 127]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_53.zip asks9_53).drop 13) [0x710031cb2a2d000000000000adc949b14a0000490000ceb14ac949464100000041ad00000000d099423ecf3db1cdadd141c9494a453171cc2eca2d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [443, 443, 447, 255, 251, 251, 255, 251, 255, 251, 251, 251, 251, 251, 255, 499, 499, 502, 502, 503, 506]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_53.zip asks9_53).drop 14) [0xc9] = true :=
  by decide +kernel

private theorem part15 : Tree.checks ((pack9_53.zip asks9_53).drop 15) [0x710031cc2a2d00cd2ec92d00d1450000d3d249b14ad089d1453e4229000000710031cc2a2d000000d446d249d1453171cd2ec92d290000710000d4d1454671ce2e31d249000049d446d1450000d249d446d1453271ca31cc2a2d00d34ad446d145d249293e4100cf420000710031cc2acf422d0000000045d34ad2493171cd2ec92dcf4229cb413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [91, 95, 339, 339, 342, 342, 343, 346, 255, 246, 502, 246, 247, 249, 497, 496, 497, 219, 467, 467, 470, 470, 471, 474, 31, 63, 287, 347, 342, 342, 343, 346]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_53.zip asks9_53).drop 16) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_53.zip asks9_53).drop 17) [0xcc2e2900007100312d4600cda1000000002e3100000000710000cb2a002e7131a2aece454900d14ac949ce45cc2e29000000d2ad0000d0a2cda1ae49ce453271ca312d463e4100000000d3ad4a4246ce450000d542ce4546490000d44ac94946ce45cc2e29000000000000d3ad424a0000c929d542ae4946ce453271ca312dcf413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [215, 351, 343, 343, 95, 351, 503, 471, 95, 351, 219, 127, 347, 95, 95, 127, 215, 351, 343, 503, 471, 347, 467, 473, 471, 467, 471, 223, 351, 467, 473, 473, 351, 415, 471, 471, 471, 475, 475, 383]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_53.zip asks9_53).drop 18) [0xcf4a46b1ce45c9493171cd2e29000000cc2aca293271cb312d3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [502, 503, 503, 251, 255, 251, 499, 499, 506, 351, 351]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_53.zip asks9_53).drop 19) [0xc9413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_53.zip asks9_53).drop 20) [0xca2e2900007100312d413e000000ad45000000a10000ad0000ada145ca2e2900000000a10000ad0000ada1453271c9312d413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [375, 375, 375, 375, 375, 375, 503, 503, 379, 379, 379, 379, 379, 379, 506, 351, 351, 351, 471, 471, 503, 475, 475, 479, 479]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_53.zip asks9_53).drop 21) [0xcd41000000002e313ecd414500cd410000ce42cf3d3ecd414549000000d03d4ac9490000ce42cf3d4a453ecd41cc2e290000004900ce42cf3d453ecd41000000000000ca294a953d000000c929953d4900ce42cf3d453ecd413271cb312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [407, 247, 95, 183, 247, 255, 95, 183, 415, 503, 439, 247, 247, 415, 411, 251, 187, 255, 415, 159, 415, 251, 243, 249, 249, 415, 251]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_53.zip asks9_53).drop 22) [0xcf45cc3d95423e000071003141ca2a2d00000000cb89393d00003d00cd89cf45cc3d95423e0000d04ace45c9493e4129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 479, 447, 351, 351, 319, 319, 319, 447, 502, 502, 503, 446, 382, 382, 447, 506]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_53.zip asks9_53).drop 23) [0x2e31000000d0a141000000cfa1423dce41454649000000000000cda146d24542953d00000000d1a24ac9493dd0a146ce45413ecc2e290000000000000000cda146d24542953d00000000ca293dd0a14a0000c9293dd0a14946ce45413e3271cb312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [247, 439, 247, 439, 247, 375, 439, 383, 439, 471, 471, 479, 503, 503, 251, 255, 443, 379, 443, 383, 443, 475, 475, 479, 251, 319, 475, 251, 251, 255, 499, 505, 505]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_53.zip asks9_53).drop 24) [0xc9] = true :=
  by decide +kernel

private theorem part25 : Tree.checks ((pack9_53.zip asks9_53).drop 25) [0xcb2a2d000000cc2ec92d3d8d290000ce458dcd3d4200008d003d000000007100313e8dca3dcb2a2d00cc2ec92d0000d04ad146cf49ce453e8dca3d2941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 479, 475, 470, 470, 471, 479, 478, 474, 474, 475, 287, 351, 315, 287, 287, 318, 315]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_53.zip asks9_53).drop 26) [0xc92e2900007100312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 503, 507, 507]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_53.zip asks9_53).drop 27) [0xca4245c941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_53.zip asks9_53).drop 28) [0xc94541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_53.zip asks9_53).drop 29) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_53.zip asks9_53).drop 30) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_53.zip asks9_53).drop 31) [0xc92e2900007100312d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [247, 247, 503, 251, 251]) (by decide +kernel))

theorem certified9_53 : Tree.Certified (pack9_53.zip asks9_53) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

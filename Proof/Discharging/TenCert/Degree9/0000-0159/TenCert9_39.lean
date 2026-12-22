import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_1
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_39.zip asks9_39).drop 0) [0x7d71320000cf454200cd2ed049413100cb2a0000d346b1cb2acf45420000d049d246cf45ca3132cb2a412d0000c92d3200c92d310000d1d049b14ace3dcf454200d246d049cf450000007d71cc2ec92d3200d246d14ad049cf45c92d314129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 455, 455, 467, 215, 31, 63, 279, 279, 311, 222, 470, 158, 159, 286, 468, 406, 279, 454, 454, 466, 467]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_39.zip asks9_39).drop 1) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_39.zip asks9_39).drop 2) [0xda49cd292e000049000000ca29d9a1424a0000d3cea13da20000cc2aca29d1ae3dd5ad4a41d84946d2452d32000000d6ad4a00d5ad000000cea13da2d44a294146d2450000000000d03daea1420000d7aecfada2c9294146d24549cb2d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [375, 255, 471, 383, 439, 439, 127, 247, 351, 255, 502, 375, 127, 127, 382, 351, 351, 255, 191, 319, 127, 127, 127, 501, 503, 503]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_39.zip asks9_39).drop 3) [0xcb2ac929322d00ca2d313d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 510, 503, 503, 383, 383]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_39.zip asks9_39).drop 4) [0xcb2ac929322d00ca2d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 510, 503, 503]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_39.zip asks9_39).drop 5) [0x4900c9adcb4245ca41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [319, 191, 191]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_39.zip asks9_39).drop 6) [0xcc45420000ca2a2d0000c92d3200c92d3129cb4541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [439, 439, 503, 446, 446, 447, 447]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_39.zip asks9_39).drop 7) [0xca46a141cb45422d3200c92d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 383, 447, 447, 447, 503, 503]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_39.zip asks9_39).drop 8) [0xcb41ca49ad46cc452d3200c92d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 255, 383, 383, 503, 503]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_39.zip asks9_39).drop 9) [0xc9] = true :=
  by decide +kernel

private theorem part10 : Tree.checks ((pack9_39.zip asks9_39).drop 10) [0x7d71320000cf454200cd2ed049413100cb2a0000d346b1cb2acf45420000d049d246cf45ca3132cb2a412d0000c92d3200c92d310000d1d049b14ace3dcf454200d246d049cf450000007d71cc2ec92d3200d246d14ad049cf45c92d314129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 487, 487, 499, 247, 63, 127, 311, 311, 375, 254, 502, 190, 191, 318, 500, 438, 311, 486, 486, 498, 499]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_39.zip asks9_39).drop 11) [0xcfa1424a0000caa1a20000cb3daecdad4a41ce4946cc452d3200c92d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 383, 383, 255, 255, 447, 383, 255, 383, 503, 503]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_39.zip asks9_39).drop 12) [0xca4245c941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_39.zip asks9_39).drop 13) [0xc94541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_39.zip asks9_39).drop 14) [0xcb41ca49ad46cc452d3200c92d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 255, 383, 383, 503, 503]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_39.zip asks9_39).drop 15) [0xb1ce45adcf4932000000004ab1ce45adcf49310000000049adb1ce45d4ca3132cb2a2d00000049d1cf49b14ace450000d1cf49b14ace4500000049d1cf49b14ace4571cc2ec92d320000add1cf494ace45c92d312900cf490000000045b1d52eadcf4932cd420000adce45d14acf49cc2ecd422900ce45cf4900cf49ce4500004ace45cf49adb1cb2ac929cd42d4322dd2313d0000d0ce45ad4600000045d0ce45ad46d62e32cf4900d046d14ace45cf49cc2e290000b1cf49d046ce45cb2ac929d4322dd33141] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [246, 247, 247, 244, 244, 244, 240, 241, 118, 119, 119, 119, 119, 247, 116, 116, 116, 116, 368, 87, 95, 87, 87, 87, 83, 87, 87, 87, 87, 86, 86, 86, 87, 86, 87, 87, 86, 84, 87, 85, 338]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_39.zip asks9_39).drop 16) [0xca2e2900cd322d0000cb3dcc4129c92d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [95, 246, 247, 247, 246]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_39.zip asks9_39).drop 17) [0xca322d00c92d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 503]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_39.zip asks9_39).drop 18) [0xc9] = true :=
  by decide +kernel

private theorem part19 : Tree.checks ((pack9_39.zip asks9_39).drop 19) [0xce2aca293e42322d00cb2d31000000ce2aca29322d00cb2d31000000cd2a49320000000045d14a7132c949cf2e2900ce2aca29d3322dd231423d000000ce2aca29322d00cb2d31d03ecc3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [343, 350, 375, 343, 502, 247, 247, 499, 499, 500, 500, 499, 375, 382, 375, 375, 343, 350, 351, 351, 375, 343]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_39.zip asks9_39).drop 20) [0xd1413e00ce2aca29cc413d322d00cb2d310000000000d1413e00000000d545a546d7a142cc413d322d00cb2d31ad0000d2ad31ce2d2a0000ca2d3200ca2d310000ca2d3200ca2d31d039d1413e000045d442cc4100000045d442cc4171cf2eca2d320000add345d442cc41ca2d313d294a0000cd2a0000d039d1413e0000add645d842cc413d2d320000d1413e0000d742a1d645cc413dcb2d31c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [119, 119, 215, 159, 127, 127, 159, 159, 245, 247, 375, 375, 375, 375, 499, 375, 375, 407, 407, 439, 407, 407, 439, 246, 245, 247, 127, 127, 383, 127, 223, 191, 247, 247, 254, 247, 254, 223, 191, 247, 247]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_39.zip asks9_39).drop 21) [0xd1413e0000b10000a5453d2e7100000000d1413e000000a10041b1000000ad000041d3ada1b1453d2e71cd2a49320000d039d1413e00000000b1004942a1cc4100000049000041ad00000049d5a5b10000d4b14ac949adcc41a142453dcf2e290000d039d1413e0000a10041000000ad0000adcc41a14245ce2aca293d000000000000d3b149ad4641a10000ad000000a50000d6aed2a5d3ad49b141a145ce2aca290000a10000ad45ce2aca29d039d1413e00000000d3b149ad4600000049000000d5a5b1490000b100d3b149ad4642a1cc410000ad00000000d7a2a549b1cc410000d3b149cc41ad000000d9a6d6ae49d5a5b1000049d5a5dab1adcc41a14245ce2aca293d322d0000d039d1413e0000000046000000d3ad46002ab14942a1cc410000b10000b1a50000a5000041d3ad0000d6ae002ad5a542cc41d3ada1b149453d0000b100490000a5000000a5c9494ab1450000a10000ad45d039d1413e0000b100490000000000d4ad464ab1c94942a1cc410000ad000041c9490000b10049cc41ad000000d8ae4ac949d5a5b1000000a5d4b14ac949adcc41a142453d29cb2d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [119, 119, 119, 119, 127, 119, 119, 119, 127, 119, 119, 375, 375, 119, 127, 127, 119, 375, 119, 119, 127, 279, 279, 279, 287, 151, 151, 159, 151, 151, 151, 151, 159, 118, 374, 375, 374, 374, 246, 246, 246, 246, 246, 246, 118, 374, 119, 119, 118, 119, 375, 374, 406, 406, 126, 126, 126, 126, 126, 127, 126, 382, 127, 127, 127, 382, 382, 126, 126, 126, 126, 127, 127, 126, 126, 382, 127, 126, 382, 382, 286, 286, 286, 287, 286, 158, 158, 158, 286, 286, 286, 159, 158, 286, 286, 286, 286, 374, 374, 374, 374, 375, 374, 374, 375, 407, 407, 119, 247, 119, 119, 375, 375, 375, 119, 119, 375, 119, 119, 247, 375, 375, 407, 407, 372, 372, 372, 372, 244, 372, 372, 373, 245, 468, 405, 500, 496, 244, 244, 244, 245, 468, 405, 500, 496, 498]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_39.zip asks9_39).drop 22) [0xd03d4a2900c92949d145cf4100cf41d1450000d03d4acf41d1452900c929cf41d1454900cf41d14500d03dcf41d14549cd292e0000cc2aca294ad03d000000ce39953ec929d03d49cf41d1452d320000d2294ad03d00c929d03d49d145cf41cb2d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [183, 183, 191, 191, 63, 191, 191, 191, 183, 181, 183, 183, 247, 183, 183, 183, 247, 183]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_39.zip asks9_39).drop 23) [0xcb2a2d000000ca2d32d53139293e00d94500d945cf3e9542000000cc2e39290000cb2aca2900004900000045add849b1cb2aca2939322dd4310000cc2e29000000cb2aca29b10000000049adb1cb2aca2939322dd431cd95d945423d0000d72e32d1490000ce953e00da4ac9493dd045cc2e29000000d246d149393dd045cb2aca2900cb2aca2900cb2aca2900d246d149cb2aca2939ce953ed045d63d322dd33141] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [159, 414, 414, 247, 438, 438, 247, 407, 439, 500, 497, 62, 62, 62, 63, 318, 63, 311, 311, 310, 62, 62, 63, 62, 62, 318, 311, 311, 311, 310, 415, 287, 311, 439, 319, 318, 318, 319]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_39.zip asks9_39).drop 24) [0xca953d42cb414549322d00c92d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 383, 447, 383, 255, 255, 503, 503]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_39.zip asks9_39).drop 25) [0xd9a1424500dba1d6454146000000dba1410000d9a142d6414546492d0000000000d4a14542d341953e000000000000e0d0953996c949464aa10000d7394ac949d9a145420000da4ac94946d645413d29000000000000000000e0d095399646a13d000000d4a1953e0000d739d9a1963d454a420000da4a46d6454171290000cc2ac92971490000000000dd4146d245ad4a7100000000dba1410000d9a142d641457146cc2a49ce292e000000000000d09546a1963d42000000d0953ddba146410000000000d4a146953e00ca290000ca299600d5adcd2aca2946a13d4200ca290000d33e9500ddadcd2aca293ddba146414adc450000de3d4200de3d410000000000d1adaed4953e42a1de3d000000d3953eaec929dba1de3d4146dc45492d32000000dba14146d845cf2e000000dba146410000000000d4a146953e000000e0d095df399646a13d42da414ad84529000041000000c9290000e2aed1ad39c9293d42a100c92900e1a2c9293ddba14146d84549cb2d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [247, 183, 119, 183, 183, 311, 183, 119, 119, 375, 119, 183, 191, 127, 287, 319, 319, 247, 255, 247, 245, 245, 247, 159, 191, 127, 287, 383, 415, 319, 191, 127, 127, 383, 254, 415, 287, 127, 254, 127, 383, 191, 191, 127, 287, 319, 319, 127, 127, 255, 127, 255, 255, 383, 127, 383, 245, 311, 245, 245, 497, 247, 245, 247, 500, 500, 497, 501, 499, 247, 247, 439, 375, 439, 375, 375, 439, 375, 247, 247, 439, 247, 375, 499, 501, 247, 375, 439, 247, 439, 375, 375, 247, 439, 439, 439, 439, 439, 471, 471, 247, 375, 247, 247, 247, 247, 247, 375, 247, 247, 499]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_39.zip asks9_39).drop 26) [0xcda1cc41953e0000cb2ac9299600cb2ac929413d42322d00ca2d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 510, 510, 383, 447, 479, 479, 383, 503, 503]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_39.zip asks9_39).drop 27) [0xca2d32cb3139294a00c929493d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 503, 503, 447, 255, 255, 447]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_39.zip asks9_39).drop 28) [0xcb2ac929322d00ca2d31393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 510, 503, 503, 447, 447]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_39.zip asks9_39).drop 29) [0x4900d64100d64149452d000000d0c949ad464a000000d9423ed53dc9494ad641452900000000d341464a00000000d9423ed53dd641714a452900c9290000c929d6417145490000d64145000000cfad414600cc2ad6414549ce292e000000d1ad41460000d246adcd2aca294a0000cfad0000db393eda3dcfad4146c92949d4452d32000000d246add8294a000000cfad4146c92949d745cb2d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [119, 247, 127, 127, 119, 247, 63, 191, 127, 127, 255, 127, 127, 255, 255, 245, 119, 247, 127, 245, 245, 247, 499, 247, 439, 439, 499, 247, 247, 247, 247, 501, 439, 439, 247, 375, 375, 247, 247, 247, 247, 247, 499]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_39.zip asks9_39).drop 30) [0xcd2e29000000000049adb10000d33d0000ceb14942ad450000490000ad00d0b1490000b100cfb149454641cc2aca29322d0000000000adc949b14a000000d146b14ac94941d24529cb2d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 247, 255, 247, 247, 247, 255, 502, 254, 254, 254, 254, 254, 255, 254, 255, 255, 254, 446, 254, 254, 254, 254, 255, 503, 503, 502]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_39.zip asks9_39).drop 31) [0xc9] = true :=
  by decide +kernel

theorem certified9_39 : Tree.Certified (pack9_39.zip asks9_39) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

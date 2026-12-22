import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_1
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_40.zip asks9_40).drop 0) [0x310000000000d846b1d0453e4232cc2a2d0000cd2ec92d320000d6423ed045c92d312900003100000049d346d045ca3132cc2a2d0000cd2ec92d3200d24ad149d045c92d3129000000d72e4632d14900d24ad346d045d149cd2e29000049d346d045cc2ac929cf322dd5313e4100ce42d431000000000049adb1d04532ca31cc2ace422d0000cd2ec92d32d431ce4229cb413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [343, 343, 94, 94, 94, 95, 343, 342, 246, 247, 255, 500, 245, 497, 215, 471, 471, 222, 223, 471, 470, 470, 343, 287, 343, 343, 94, 95, 350, 350, 343, 342, 342]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_40.zip asks9_40).drop 1) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_40.zip asks9_40).drop 2) [0xd649cf452d3200cb2d314600cea100000000d749cd292e0000cc2aca294ad3add649cf452d3200d3adcf450000d1a2cea1aecf4549cb2d31463e41000000d749cd292e000000ca2900d2aed4ad424ad64946cf452d32000000d4ad4a46cf45000000c929d542ae46cf4549cb2d31d0413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [215, 351, 127, 343, 95, 127, 351, 95, 95, 351, 469, 471, 471, 215, 351, 343, 350, 351, 469, 471, 471, 351, 415, 471, 351, 471, 471, 383]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_40.zip asks9_40).drop 3) [0xcb2e2900cd322d00000000ce4a46b1cc45c94929ca2d313d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [247, 255, 247, 502, 503, 503, 502, 351, 351]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_40.zip asks9_40).drop 4) [0xc9413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_40.zip asks9_40).drop 5) [0xcd89413e000000ad450000cc2e290000cb2ac92900cb2ac929a100000000002aa549b10000ce49b1ad00000000a5cf49aeb10000a5d0b1ada145322d000000a10000ad0000ada14529ca2d31413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [375, 375, 375, 375, 375, 375, 502, 127, 127, 127, 127, 383, 383, 127, 127, 127, 382, 383, 127, 255, 382, 382, 503, 503, 502, 351, 351, 351, 415, 479, 479]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_40.zip asks9_40).drop 6) [0xd142d23d4a294500c929493ed0410000000000d142d23d3e454ad041290000c92945d041490000d0414500d0410000cc2a3ed0414549ce292e0000000000ca294a4295000000cd2aca294a953d000000c92942950000cf89c929953d49d3453ed0412d320000000000d5294a953d3ed445d04100000000c929953d3ed445d04149cb2d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [247, 95, 183, 447, 247, 255, 95, 183, 447, 191, 95, 191, 63, 63, 255, 255, 95, 191, 255, 63, 63, 415, 245, 415, 247, 245, 245, 247, 247, 439, 415, 247, 247, 501, 247, 439, 247, 247, 247, 415]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_40.zip asks9_40).drop 7) [0x31000000d345cf3d9542cc2a2d000000ce39893d00003d00d089d345cf3d9542293e0000310000000000000000ad46d2493989d14596000000ad46d249d1453dcb31323ecc2a2d000000cd2eca2d3200d44ac949d145ca2d313e2941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 503, 503, 479, 254, 255, 255, 254, 255, 255, 446, 446, 479, 503, 479, 502, 502, 447, 351, 351, 319, 319, 319, 446, 382, 382, 502, 502, 447]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_40.zip asks9_40).drop 8) [0xcc2a49ce292e0000d445000000000000cfad42a1ae49d4454600004500000049d0a146d44542953d00004900d3a10000d5ad9500cd2aca293dd3a14a0000c9299500d6a2c9293dd3a14946d145413e2d32000000d3a14146d24500000000000000d0a195423d4a000000d6a23dd3a14a413e46d24529000000000000d09542a13d0000c9293dd3a1413e46d24549cb2d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [247, 439, 471, 319, 191, 415, 447, 127, 247, 439, 247, 191, 351, 383, 319, 255, 447, 127, 247, 247, 255, 255, 191, 415, 255, 319, 319, 255, 127, 127, 191, 191, 383, 319, 319, 351, 319, 191, 383, 351, 383, 415, 479, 501, 501, 503, 503]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_40.zip asks9_40).drop 9) [0xc9] = true :=
  by decide +kernel

private theorem part10 : Tree.checks ((pack9_40.zip asks9_40).drop 10) [0x31000000000049000045000045d049adb13d8dca3132cc2a2d0000cd2ec92d320000000045d14ad0493d8dc92d312900cf45000000cc2a2d0000d1d049b14a293ecf458dce3d420000008d003d32d049000000d246d049cf453e8dcb3d3100000049d246cf45ca3132000000d049d246cf45ca31323e8dcb3dcc2a2d0000cd2ec92d3200d14ad049cf45c92d310000c92d3200c92d3100d246d049cf450000d246d049cf4571cd2ec92d3200d246d14ad049cf45c92d313e8dcb3d2941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 215, 467, 215, 471, 471, 471, 215, 471, 471, 222, 470, 478, 222, 223, 471, 215, 471, 470, 468, 468, 469, 497, 31, 63, 286, 286, 351, 287, 55, 63, 279, 279, 311, 311, 62, 62, 62, 62, 62, 62, 286, 286, 311, 310, 310]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_40.zip asks9_40).drop 11) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_40.zip asks9_40).drop 12) [0xd149ca292e0000490000008d00cca100cca18d3d4200008d0000cba1a200cdaecfad4a0000cba1a200cdaecfad4a8d3d41d04946ce452d320000000000008d3d424a0000008d3d4146ce450000000000008dcc3daea1420000008d3d4146ce4549c92d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [471, 471, 471, 471, 479, 383, 439, 439, 127, 471, 471, 471, 471, 471, 375, 319, 127, 127, 351, 223, 255, 351, 223, 255, 479, 479, 415, 415, 351, 479, 319, 127, 127, 501, 503, 503]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_40.zip asks9_40).drop 13) [0x8d3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479, 383, 383]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_40.zip asks9_40).drop 14) [0xcb2ac929322d00ca2d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 510, 503, 503]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_40.zip asks9_40).drop 15) [0x4900c9adcb4245ca41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [319, 191, 191]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_40.zip asks9_40).drop 16) [0xcc45420000ca2a2d0000c92d3200c92d3129cb4541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [439, 439, 503, 446, 446, 447, 447]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_40.zip asks9_40).drop 17) [0xca46a141cb45422d3200c92d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 383, 447, 447, 447, 503, 503]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_40.zip asks9_40).drop 18) [0xc9] = true :=
  by decide +kernel

private theorem part19 : Tree.checks ((pack9_40.zip asks9_40).drop 19) [0xcb454200ca2a412d0000cb45420000c92d3200c92d314129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [471, 471, 503, 415, 319, 478, 415, 319, 478]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_40.zip asks9_40).drop 20) [0xc941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_40.zip asks9_40).drop 21) [0xc9] = true :=
  by decide +kernel

private theorem part22 : Tree.checks ((pack9_40.zip asks9_40).drop 22) [0xcb454200ca2a412d0000cb45420000c92d3200c92d314129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 503, 447, 383, 510, 447, 383, 510]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_40.zip asks9_40).drop 23) [0xcf4932000000b1ce45adcf493100d4ca3132cb2a2d0000d1cf49b14ace45000000d1cf49b14ace4571cc2ec92d3200d1cf494ace45c92d3129000000d52eadcf4932cd4200ce45d14acf49cc2ecd4229000049000045000045cf49adb1cb2ac929cd42d4322dd2313d000000d0ce45ad46d62e32cf4900d046d14ace45cf49cc2e2900cf49d046ce45cb2ac929d4322dd33141] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [246, 255, 244, 245, 496, 118, 118, 118, 118, 118, 118, 119, 372, 117, 370, 87, 87, 119, 339, 87, 119, 342, 86, 95, 87, 340, 339]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_40.zip asks9_40).drop 24) [0xca322d00c92d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [247, 503, 247]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_40.zip asks9_40).drop 25) [0xc9] = true :=
  by decide +kernel

private theorem part26 : Tree.checks ((pack9_40.zip asks9_40).drop 26) [0xca2e2900cd322dcc31423d00cb3ec93d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [351, 503, 503, 502, 383, 351]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_40.zip asks9_40).drop 27) [0x31cd2d2a0000cf39d0413e0000ce2eca2d32000045d142cc41ca2d313d294a00000000d0413e000045d242cc413d2d3200cb2d31c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [247, 127, 127, 223, 191, 247, 503, 375, 375, 503, 503, 415, 415, 247, 247, 255, 255]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_40.zip asks9_40).drop 28) [0xcd2a49320000d1413e0000a10041000000ad0000adcc41a142453dcf2e290000d1413e00ce2aca293d00ce2aca2900ce2aca29d039d1413e000000000000d2b149ad4642a1cc4100000041000041ad000000d5ae49d4a5b10000a5d6b1adcc41a14245ce2aca293d322d0000d1413e0000a100410000a5000000ad000041d2ada1b149453d0000d039d1413e00000000b1004942a1cc4100000049000041ad00000049d4a5b10000d3b14ac949adcc41a142453d29cb2d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [119, 127, 119, 119, 127, 375, 375, 119, 119, 375, 119, 119, 127, 383, 375, 407, 407, 374, 374, 374, 374, 246, 246, 246, 374, 374, 375, 470, 407, 126, 126, 382, 127, 127, 382, 382, 382, 382, 382, 127, 126, 382, 382, 383, 382, 414, 414, 502, 471, 439, 375, 375, 375, 375, 375, 375, 375, 375, 471, 439, 500, 500, 499]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_40.zip asks9_40).drop 29) [0x49cf45cd4100cf4500cd41cf452900cd41cf454900cd41cf4500cd41cf4549cc292e0000ca294ace3d00c929ce3d49cd41cf452d3200ce3d00ce3d49cf45cd41cb2d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [183, 183, 191, 191, 191, 183, 183, 183, 183, 245, 183, 183]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_40.zip asks9_40).drop 30) [0xcf3e954200000000cb2aca2939322dd33100000000cb2aca2939322dd331cd95d545423d00d1490000d64ac9493dd045cc2e2900cb2aca29000000cb2aca2939ce953ed045d43d322dd23141] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [414, 415, 415, 502, 247, 439, 500, 318, 319, 375, 311, 318, 319, 375, 311, 415, 287, 319]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_40.zip asks9_40).drop 31) [0xcc2a49ce292e000000d4a146410000000000d1a146953e000000cd2aca2946a13d42000000d03e9500cd2aca293dd4a146414ad54500004100000000d1953e42a1d63d00c929d4a1d63d4146d545492d3200cf2e00000000000000d7399646a13d42d3414ad245290000000000c9293d42a10000c9293dd4a14146d24549cb2d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [247, 439, 247, 439, 319, 191, 247, 439, 383, 127, 191, 439, 383, 247, 501, 191, 415, 447, 447, 447, 127, 127, 255, 447, 319, 127, 255, 127, 191, 447, 383, 319, 447, 383, 255, 255, 255, 501, 501, 503, 503]) (by decide +kernel))

theorem certified9_40 : Tree.Certified (pack9_40.zip asks9_40) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

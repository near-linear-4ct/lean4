import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_0
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_22.zip asks9_22).drop 0) [0xcb35393100000000cd32ca31393545cc2a2dc92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [502, 494, 495, 254, 495, 495, 502, 255]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_22.zip asks9_22).drop 1) [0xd1a1ad4ad74546000000d0ad4a46d7452900000000000000d69a95d8993ed93d41a1c929aed74546493100000000d1a1ca29ad4ad745000000000000d69a95d8993ed93d41a1c929aed74549462d00000000d1a1ad4ad745460000cf32cc2a464900000000d0ad4ac949d7453d460000000000d3a241d2a1aed0ad4ac949d7454639290000000000ca29d1a1ad4ad745000000d941a1c929aed745493d4600000000cd2aca29ae00cd2ad1a1ca29ad4ad74500000000003dd899a24100000000954200d4423d990000d5953ed93dd89941a1c929aed745494639ce322dcb3135] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [439, 439, 183, 183, 183, 191, 183, 183, 183, 247, 247, 375, 247, 119, 375, 119, 375, 231, 231, 367, 231, 359, 111, 487, 367, 119, 119, 375, 119, 375, 359, 111, 487, 367, 497, 127, 245, 373, 119, 127, 431, 431, 431, 239, 239, 367, 239, 367, 239, 367, 431, 431, 431, 239, 239, 367, 367, 367, 239, 367, 239, 367, 239, 127, 487]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_22.zip asks9_22).drop 2) [0xca322dc93135] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 495]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_22.zip asks9_22).drop 3) [0xcfa5450000a50000a545a131ca2d4a2900c929490000cc2a4900000000cfa5450000003a950000003a9541a13dc9490000cfa545000000d08500ad46a5000000953d0041cfa545a1c949394a290000ca294a00c929490000cd2aca294a0000cfa5450000a50000a545a1c9294939ce322dcb3135] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [119, 119, 119, 127, 127, 127, 247, 247, 231, 231, 239, 375, 311, 311, 311, 375, 359, 383, 375, 375, 375, 423, 487, 423, 423, 487, 423, 367, 367, 487, 247, 245, 245, 239, 367, 367, 367, 367, 367, 367, 487, 239, 239]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_22.zip asks9_22).drop 4) [0x3d000000a13d41000000a141959939290000cb2ac92939cc322dca3135] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [502, 487, 439, 439, 319, 439, 439, 439, 439, 447, 375, 487, 502, 495]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_22.zip asks9_22).drop 5) [0xce4641cb45cd4900cb4500cc4acb4529cd49000000ce46cb45413d00000049ce46cb454139ca322dc93135] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [119, 119, 439, 359, 423, 431, 247, 245, 239, 431]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_22.zip asks9_22).drop 6) [0xcfb14ac949ce45993d413929000000cc2aca294139cd322dcb3135] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [502, 447, 487, 247, 255, 439, 439, 447, 487, 502, 495]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_22.zip asks9_22).drop 7) [0xca322dc93135] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 495]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_22.zip asks9_22).drop 8) [0xc9] = true :=
  by decide +kernel

private theorem part9 : Tree.checks ((pack9_22.zip asks9_22).drop 9) [0xb1d045add1490000000045b1cd2eadd14900000046d149b1d045d73e42310000d6893ece32ca310000d846b1d045d73e42cc2a2d00d045d24ad149c92d0000add045d24ad1493100000049d2d149b14ad045d73e42290000d3d045ad46d14900000045d3d045ad46cd2ed149310000b1d149d346d045cc2a2d00d346d24ad045d14929d53e41000000b1d045add149cf4200004500000046b1d045cd2eadd149cf423100004900d14900d446d149adb1d045cc2acf422d0000d446add045d24ad149cf4229cb413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 95, 94, 94, 94, 94, 92, 93, 93, 94, 94, 84, 87, 85, 223, 222, 223, 220, 220, 220, 212, 213, 31, 31, 31, 95, 223, 87, 30, 31, 278, 278, 30, 95, 31, 92, 92, 92, 94, 84, 87, 85]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_22.zip asks9_22).drop 10) [0xcb3e4100ca42c9413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [95, 223, 95]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_22.zip asks9_22).drop 11) [0xca3e4100c9413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479, 383]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_22.zip asks9_22).drop 12) [0xc9] = true :=
  by decide +kernel

private theorem part13 : Tree.checks ((pack9_22.zip asks9_22).drop 13) [0xc989cc423d00caa1cd3ecb3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [287, 287, 351]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_22.zip asks9_22).drop 14) [0xc9413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 383]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_22.zip asks9_22).drop 15) [0xcf89294a00c92949cd413e00000000ccad31ca2d2ace294a0000cb322d0000000000ada1a546d04531c92949cd413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [95, 95, 95, 127, 127, 215, 215, 222, 215, 223, 223, 223, 415, 223, 223, 415]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_22.zip asks9_22).drop 16) [0xb10049000000a50000a5c949b14a45312900cc2aca292d00000000a10000ad458931000000a10000ad45890000a10000ad4500000046a10000a10000a1ad4589312900cc2aca290000a10000ad45cc2aca29892d000000a10000ad0000ada145310000a10000ad0000ada1450000b100490000b10049a10000490000b10049ad00000049cfa5b10000d1b14ac949ada145312900cc2aca2900cc2aca29a100000000002aa549b10000d049b1ad00000000a5d449aeb10000a5d8b1ada1452dce89413e0000cc2a2d0000b10049290000cc2a2d0000b1004929a1000000002a49b1000000cc2a2d00000000a5c949ae4229b1a100000000b1004931290000d049b12d0000000000d1b14ac949423129000000a5d9b1422da1ad450000460000a5450000a1000000a1d0adb145cb2a49000000b14600000000cd2edaa246a5cb2ab149000000b146000000cfa5d0ad46cb2ab149a100000000d4aed5a2cb2aa5b1490000b100d0b149ad000000a500d3a6d4aecb2acfa549b10000b1cfa50000a5d0b149ada1453100000000db46a54ab1c94900000000cfa5464ab1c949a100000000d5a2a54ab1c9490000d14ab1c949ad000000d7ae4ac949cfa5b1000000a5d1b14ac949ada1450000000000db4aa2ad46a5000000db46a54ab1c949000000cfa5ad46000000d1adcfa5464ab1c949a100000000d7aed5a2a54ab1c9490000d5a2a500d14ab1c949ad0000a50000d3a6d7ae4ac949cfa5b10000a500d6b2cfa5d1b14ac949ada145312900004900000000daa2a5b1490000b100d0b149ad46cc2aca29000049000000cfa5b1490000b100d0b149ad46cc2aca29a100000000ddaeca294aa500002a00d4aed5a200d4aed5a22aa549b10000d5a2a50000d5a2a54900d24ad049b1ad0000a50000ca294a00d3a600d3a62a49cfa500dc4acfa5d449aeb100d3a600d3a649cfa5d8b1ada1452d413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 127, 127, 127, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 382, 127, 126, 127, 127, 127, 127, 126, 126, 126, 126, 127, 127, 126, 126, 126, 126, 126, 382, 127, 127, 127, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 119, 119, 119, 119, 127, 119, 127, 119, 119, 127, 127, 127, 119, 127, 127, 119, 127, 127, 127, 119, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 382, 126, 127, 126, 126, 126, 126, 126, 126, 126, 380, 126, 126, 126, 126, 126, 126, 372, 372, 244, 372, 372, 244, 244, 244, 117, 95, 95, 351, 95, 127, 351, 343, 350, 95, 95, 95, 95, 127, 343, 350, 95, 95, 351, 351, 350, 350, 127, 95, 350, 95, 127, 95, 95, 127, 350, 350, 95, 95, 127, 350, 350, 31, 31, 31, 31, 287, 63, 31, 31, 31, 286, 63, 31, 127, 286, 286, 31, 63, 31, 31, 63, 31, 31, 63, 31, 31, 31, 31, 63, 31, 31, 63, 279, 279, 279, 279, 279, 279, 286, 286, 286, 286, 286, 286, 406, 350, 350, 350, 351, 414, 351, 351, 351, 351, 351, 351, 351, 287, 287, 287, 351, 343, 343, 343, 351, 407, 350, 350, 350, 351, 414, 470, 414, 159, 159, 159, 159, 223, 159, 159, 223, 407, 414]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_22.zip asks9_22).drop 17) [0xca450000cc294a0000cc294acd42950000d02acc294a000000c989312900c9892dcd420000cd42cf46add02acc294a953dca45ce493ecb41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 126, 63, 63, 119, 126, 95, 95, 31, 63, 31, 63, 415]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_22.zip asks9_22).drop 18) [0xcb2a493d00003d0000da49b1d545d03d954200000000d28a95ce89393d00d545000000adda49b1d5453d000000adda49d189b1d545d03d95423100000000d28a95ce89393d00d545000000ce8939b1d5453d0000000049add189b1d545d03d9542cc2a2d000000d18995390000cf89950000ca2d0000d8c949b14ad545318a00ca2d0000d8c949b14ad54531d28a95ce89393d000000d4899639d545000000d8c949b14ace8939d5453d000000d8c949b14ad38a39d189d545d03d9542293e0000d7d545463ed6490000d7d54546cd2ed6493e3100000000d746d649960000d746d649968a390000d746d6499600d746d6490000b1d746d649963989d93dd5453ecc2a2d00d54500db4ac94900db4ac94900db4ac94900d746db4ac949968a390000db4ac9499600db4ac94900d746db4ac949963989d93dd5453e2941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 223, 175, 399, 255, 223, 191, 191, 415, 254, 255, 223, 175, 399, 190, 414, 191, 415, 430, 414, 252, 414, 245, 407, 191, 191, 431, 31, 63, 271, 287, 287, 287, 63, 191, 311, 31, 63, 279, 287, 303, 271, 287, 287, 287, 190, 190, 190, 190, 286, 271, 95, 286, 318, 286, 302, 286, 190, 191, 190, 94, 127, 95, 286, 318, 286, 302, 286, 436, 183, 342, 342, 372, 372, 279, 415]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_22.zip asks9_22).drop 19) [0xca2a2dc92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [510, 510, 255]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_22.zip asks9_22).drop 20) [0xd29542ad4a3dd44146d345000000000000ccadaecf9542a13dd441d3454649000000000000c949ae4a9546d345000000000000cead42a1c949ae4ad3454600000000c949ae4a46d3450000490000cead4ac949cfa146d34542953dd4413e2900000000000000cf4295a13e46294ad34500000000cead46294ad34500000000d0a1ad46000000d196ceada146294ad34500cfa10000cfa1d2ad4600cd8900cd89ceadcfa146294ad34595423dd44100000000c92995423dd4410000000000cf4295a1ae0000cd8995c9290000ccadc929ae00d5ccadc929aecf9542a13dd4413e46d345493100d44100000000cfa100cfa149429546d3450000000000ca29d0ad42a14a0000c92900ccadd5ccad42a1ae49d34546000000ca294a0000ccadc929ae4946d3450000ca294a00c929490000cb2aca294a0000cd89aec92949cfa146d34542953dd4413e2d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 127, 191, 127, 127, 127, 127, 63, 383, 63, 127, 383, 287, 159, 351, 95, 287, 31, 127, 351, 159, 63, 287, 287, 319, 415, 351, 63, 383, 191, 159, 287, 287, 159, 319, 415, 127, 127, 383, 127, 63, 63, 63, 127, 127, 351, 31, 127, 63, 95, 127, 127, 319, 383, 63, 127, 319, 351, 63, 415, 127, 31, 127, 55, 127, 119, 119, 311, 383, 127, 383, 343, 287, 31, 351, 127, 351, 279, 319, 127, 287, 319, 407, 87, 127, 55, 183, 151, 119, 87, 63, 117, 119, 31, 119]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_22.zip asks9_22).drop 21) [0xcc2e00d2a1d845493d950000cc2e00d0a1d84549950000cc2e0000d389b1d5a1d8454996cd953d41423e310000000000cf89d2a13d95000000d4a245d0a1950000d389d5a100da4ac9494596cd953d41423e000000000000d6a245cf89d2a13d950000d18900d189d4a245d0a195000000000000d7ad4ac949b18a39d389d5a100cea1da4ac9494596cd953d41423e31290000000000cf89d2a1cb2aca293d950000d189d0a1cb2aca29950000d389d5a100cea1d9add84945cb2aca2996cd953d41423e2d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [254, 446, 351, 446, 351, 446, 351, 351, 383, 479, 255, 255, 255, 191, 447, 447, 351, 447, 447, 351, 447, 447, 351, 351, 383, 479, 247, 439, 351, 439, 439, 351, 439, 351, 351, 383, 479, 446, 255, 508, 351, 446, 508, 351, 446, 508, 351, 351, 383, 479, 502]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_22.zip asks9_22).drop 22) [0xca2d000000cb8941950000000000a545a19500000000cca1a54600000096a1cda54539413d31294a00c929493e] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 383, 479, 383, 383, 383, 383, 495, 383, 383, 383, 383, 479, 447, 479, 479, 503, 255, 255, 447]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_22.zip asks9_22).drop 23) [0x95000000b1004900a5a141312900009500000096a1412d3e] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 479, 383, 383, 479, 383, 255, 255, 255, 383, 383, 479, 503, 510, 447]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_22.zip asks9_22).drop 24) [0xcc4146c94500c945ca4a29cb49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_22.zip asks9_22).drop 25) [0xcb2a2d00ca2d0000cdc949b14acc450000cdb14ac949cc45413129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 255, 503, 510, 510]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_22.zip asks9_22).drop 26) [0xc9] = true :=
  by decide +kernel

private theorem part27 : Tree.checks ((pack9_22.zip asks9_22).drop 27) [0xd14900003d000000cd2eadd1493e000000b1d045cd2eadd1493d8d3100003d0000ce32ca313e00d149d04500000046d149b1d045ad3d8dcc2a2d00c92d000045d24ad1493100c92d000045d24ad149313d00000045d24ad149c92d00d045d24ad149313e0000add045d24ad1493d8d29000000cc2ab12d0000d2d149b14a29d045000000000046d149b1310000d546cc2ab12d00000049d2d149b14a293ed0458dcf3d420000d43e8dcb3dd1490000d3d045ad46cd2ed14900cd2ed149d43e8dcb3d3100d149d346d045000049d346d045d43e8dcb3dcc2a2d00d346d24ad045d14900d346d24ad045d149d43e8dcb3d2941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 223, 206, 207, 206, 460, 204, 205, 453, 452, 15, 15, 15, 14, 15, 14, 31, 15, 262, 271, 15, 31, 270, 31, 270, 47, 63, 15, 7, 15, 271, 15, 31, 263, 15, 31, 263, 46, 47, 46, 47, 262, 271, 270, 270, 44, 47, 46, 268, 15, 271, 270, 270, 292]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_22.zip asks9_22).drop 28) [0x3d4200008d003d4131290000003d4200008d003d412d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [207, 207, 223, 207, 111, 63, 207, 207, 223, 207, 111, 63, 231, 238]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_22.zip asks9_22).drop 29) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_22.zip asks9_22).drop 30) [0xc9] = true :=
  by decide +kernel

private theorem part31 : Tree.checks ((pack9_22.zip asks9_22).drop 31) [0x8d3d42000000000045cc4ac949312900cb2aca292d0000000045cc4ac949312900cb2aca292d8d3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [462, 207, 207, 455, 462, 462, 207, 207, 455, 462, 335, 335, 335, 367, 319]) (by decide +kernel))

theorem certified9_22 : Tree.Certified (pack9_22.zip asks9_22) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

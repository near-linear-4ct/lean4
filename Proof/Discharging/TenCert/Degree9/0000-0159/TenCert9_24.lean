import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_0
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_24.zip asks9_24).drop 0) [0xce2e310000d5413e000000da45a546000045db42a1d5413d0000d039d5413e00000000d742adda45a5460000adda45db42a1d5413d31290000d039d5413e00cd2aca29cf32cb31d5413d2d0000cf322d000000db42a13dd54131000000000000da45a546dba1423dd541cf322d0000da450000da45460000da4546a1a5420000da45460000d7a546dba1da45423dd54131ad00d3ad000000db42a13dd541ce2ed3ad31cd2d2a000000a100d2add6a146a5da45ca2d00d2ad000000d43e42a10000d8a242d2add6a146a5da4531d541d93d294a0000d5413e0000db42a1da45d5413dcc2a0000d039d5413e000000d1ada5460000addb42a1da45d5413dcf322d000000a100d1add6a146a5da45000000dc42d1ada5460000d646a5d1addb42a1da453dd54131c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 383, 127, 127, 127, 95, 95, 127, 95, 119, 119, 119, 127, 127, 151, 151, 117, 117, 213, 151, 351, 351, 287, 383, 351, 351, 343, 343, 351, 343, 124, 124, 220, 244, 127, 127, 127, 383, 95, 127, 95, 127, 127, 95, 119, 127, 127, 119, 215, 245, 126, 126, 222, 246, 245, 246, 159, 159, 127, 127, 127, 127, 127, 127, 159, 159, 119, 119, 119, 127, 127, 215, 159, 252, 245]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_24.zip asks9_24).drop 1) [0xd139d2413e00000046b10000b10000b1a5453d0000d139d2413e000000dd42a1cc41b10000a5000041d4ad00dd42d4adcc41a1b1453dcd2a490000b10000a545cf2e0000000000d3a141a546cf2ecd2ab10000a50000ad0000d8aed3a5d4ad41a1cf2ecd2ab1454900000046a10000a10000a1ad45d139d2413e000000b14600000000d4adcf2ea546cd2ab149000046000000d4ad46002ab149dd42a1cc410000dd42a1cc410000ddcc41cf2e42a1b10000dd42a1cc41000000dda142cc414acf2eb1a50000dd42a1cc410000dd42a1cc41a50000d8aecf2ea5cd2acc41d4ad00d8aedd42d4adcc41a1b149453d3100000000dca5464ab1c949000049000049a500000000daae41d5ada10000addba1a5c9494ab14500000046a10000a10000a1ad45d139d2413e00000000dca5464ab1c9490000b10049dd42a1cc4100000000a5c949aeb10000d5b1c9494aad00000000d9a2a54ab1cc41c9490000d54ab1c949cc41adddcc41a142453d00000000d3a141a54600000041000000d5ada141dca5464ab1c94900000000d6a6ad41a1c9490000d3a141c949a50000a5000000d6a6daae41d5ada1000041d5addba1a5c9494ab1450000b10049000049000000b10049ad46a10000490000000049d7a542b1a10000b10049000000d5b14ac94942a1ad45d139d2413e00000000dc4aada546000000dca5464ab1c94900000000dca5464ab1c949dd42a1cc4100000000a5c9494a00da4a00da4aa5c949aeb1000000a5d5b1c9494aad00000000daaed9a2a54ab1cc41c9490000d9a2a500d54ab1c949cc41adddcc41a142453d3129000041000046000049000000d3a5b1490000b100d4b149ad4641a1000041000041ad0000ad000049d3a50000a500d6a6d8aed3a5d4ad49b141a145ce2aca2900000046a10000a10000a1ad45ce2aca29d139d2413e00004900000000d032cb31a5b1490000b100d4b149ad4600000000d4b149ad46dd42a1cc41000000d8ae49b10000a500d4b149ad00000000d8aed9a2a549b1cc410000b100d4b149cc41adddcc41a14245ce2aca293d2d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [126, 126, 126, 382, 126, 126, 127, 126, 126, 126, 382, 126, 127, 127, 126, 382, 382, 126, 126, 126, 374, 127, 127, 127, 126, 126, 286, 286, 286, 286, 286, 286, 286, 30, 158, 158, 158, 158, 286, 286, 286, 286, 286, 286, 158, 158, 158, 30, 31, 31, 30, 30, 286, 286, 286, 286, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 31, 63, 287, 31, 31, 63, 31, 31, 287, 63, 31, 31, 31, 31, 63, 287, 63, 31, 31, 31, 63, 31, 31, 31, 31, 31, 159, 159, 63, 31, 159, 63, 63, 127, 31, 63, 63, 31, 31, 159, 63, 31, 159, 159, 127, 119, 119, 127, 127, 127, 119, 127, 119, 119, 375, 127, 119, 119, 127, 127, 127, 127, 119, 279, 279, 279, 279, 279, 279, 279, 23, 23, 23, 31, 31, 151, 151, 151, 151, 151, 151, 151, 159, 151, 382, 380, 126, 127, 126, 127, 127, 124, 125, 252, 127, 126, 126, 126, 127, 127, 126, 382, 127, 127, 126, 127, 380, 126, 126, 126, 126, 126, 126, 286, 286, 286, 286, 286, 286, 286, 284, 284, 284, 284, 158, 158, 285, 284, 156, 156, 158, 156, 156, 156, 157, 373, 372, 372, 244, 244, 373, 372, 244, 404, 404, 244, 244, 244, 244, 244, 244, 244, 404, 404]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_24.zip asks9_24).drop 2) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_24.zip asks9_24).drop 3) [0xca413ecb3d294a00c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 479, 447, 255, 255]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_24.zip asks9_24).drop 4) [0x0] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_24.zip asks9_24).drop 5) [0xc9] = true :=
  by decide +kernel

private theorem part6 : Tree.checks ((pack9_24.zip asks9_24).drop 6) [0xd0953100d095ca2a2d00cf39d095293e0000ca2a2d0000ccc949b14a29cb45d19542cd3dce41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [31, 63, 286, 286, 287, 286, 286, 310, 287]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_24.zip asks9_24).drop 7) [0xc94100ca42c9414549] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [319, 255, 255]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_24.zip asks9_24).drop 8) [0xc9] = true :=
  by decide +kernel

private theorem part9 : Tree.checks ((pack9_24.zip asks9_24).drop 9) [0xd3a1d241953e0000cd2e0000000000cd2e002ad6ad46b139a1d8454996da413d423100000000d3a1d241953e00000000000000d7ad46b1c9494a39a10000dbaddcb14ac9494596da413d4200000000d045a1410000410000d4a245d3a1d241953e0000000000d7ad4ac949b13900000000d7ad46b1c9494a000000d9ad4600d5cf95d7ad46b1c9494a39a10000dbada100dbaddcb14ac9494596da413d42312900000000d045a14100004100d139d3a1d241953e00000000ce32cb3139a1000000dbadd84939a20000dcb14adbadd849a145cc2aca2996da413d422d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 254, 446, 446, 502, 446, 446, 383, 447, 351, 351, 415, 415, 319, 383, 255, 255, 255, 255, 255, 255, 255, 191, 255, 191, 255, 255, 255, 191, 447, 383, 447, 447, 351, 351, 415, 415, 319, 383, 255, 247, 247, 255, 247, 255, 439, 439, 383, 439, 471, 471, 383, 254, 508, 254, 254, 446, 446, 508, 383, 446, 478, 478, 383, 502]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_24.zip asks9_24).drop 10) [0xcb39294a00c92949953e00000000ccad31ca2d2ace294a00cd39c929493d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 254, 247, 255, 255, 191, 447, 191, 255, 415, 447]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_24.zip asks9_24).drop 11) [0xa1953e000000cc2e0000000000cea64541a1002ab10000000000a14146002ab1000000a10041002ab145a54939310000000000b10049a1410000a10000a141a53900000000b10049a1410000b100490000b1004945a5000000000000cea6454ab1c949a14100000000000045b1c9494a009542a10000b100490045cda141a539312900cb2aca29000000000000cea64549b1a1410000a10000a141a5cb2aca29392d3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [382, 382, 382, 383, 127, 127, 254, 254, 383, 383, 446, 383, 127, 127, 255, 383, 127, 127, 127, 255, 383, 383, 255, 255, 255, 255, 383, 383, 191, 191, 255, 191, 191, 255, 191, 191, 255, 383, 383, 375, 375, 375, 383, 247, 247, 255, 383, 383, 439, 254, 382, 382, 383, 255, 254, 382, 382, 382, 254, 255, 254, 127, 127, 383, 383, 255, 508, 446, 502, 319, 319, 415, 447]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_24.zip asks9_24).drop 12) [0xccad312900ccad2dcd41460000cc46adce2aca294acb49c945] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 126, 127, 127, 247, 254, 127]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_24.zip asks9_24).drop 13) [0xcb2a49000000004146ce45adcd2e00d2b100cf41d2b146ce4549310000d249000046d249adb10000d2b149cf4641ce45cc2a2d00000049d0c949b14a000000b14ac949cf4641ca2d0000ad0000d1b2adc949d0c949b14a0000d0b14ac949cf464131ce4529] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 255, 255, 255, 247, 255, 255, 247, 247, 247, 255, 254, 254, 255, 255, 254, 255, 255, 252, 252, 253, 252, 500, 500]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_24.zip asks9_24).drop 14) [0xcca1ad4ace4546000000cbad4a46ce452900000000000000cd9a95cf993ed03d41a1c929aece4546493100000000cca1ca29ad4ace45000000000000cd9a95cf993ed03d41a1c929aece4549462d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447, 447, 255, 255, 383, 255, 383, 255, 383, 447, 447, 447, 255, 255, 383, 383, 383, 255, 383, 255, 383, 255, 255, 503]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_24.zip asks9_24).drop 15) [0xca2d0000cba5450000a50000a545a131294a00c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 383, 383, 383, 383, 383, 383, 503, 255, 255]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_24.zip asks9_24).drop 16) [0xcb4641c945ca49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 447]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_24.zip asks9_24).drop 17) [0xc9] = true :=
  by decide +kernel

private theorem part18 : Tree.checks ((pack9_24.zip asks9_24).drop 18) [0xd1490000cd2eadd14900d045d53e423100ce32ca3100d045d53e42cc2a2d000045d24ad149c92d00d045d24ad149310000d2d149b14ad045d53e422900d1490000d3d045ad46cd2ed1493100d149d346d045cc2a2d00d346d24ad045d14929d43e4100d149cf42000000b1d045cd2eadd149cf42310000d149000046d149adb1d045cc2acf422d0000add045d24ad149cf4229cb413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [95, 127, 94, 95, 95, 94, 92, 95, 94, 340, 255, 222, 220, 221, 468, 31, 95, 95, 87, 95, 286, 342, 286, 348, 95, 340]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_24.zip asks9_24).drop 19) [0xca3e4100c9413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 479, 127]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_24.zip asks9_24).drop 20) [0xc9] = true :=
  by decide +kernel

private theorem part21 : Tree.checks ((pack9_24.zip asks9_24).drop 21) [0xca423d00cb3ec93d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [351, 351, 351]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_24.zip asks9_24).drop 22) [0xca413e0000cb294a00c92949ca413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 223, 255, 479, 479]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_24.zip asks9_24).drop 23) [0xa10000ad458931290000cc2aca29892d00000000a10000ad0000ada14531290000a10000ad0000ada1452dcd89413e0000a10000a10000a1ad450000cb2a4900004600000000d6a246a5002ab149000046000000cfad46002ab149a100000000d3a2002aa5b1490000cfb149ad000000d2ae002acea549b10000a500cfb149ada145310000b100490000b10049a10000490000b10049ad00000049cea5b10000d0b14ac949ada14500000000d746a54ab1c94900000000cea5464ab1c949a100000000d3a2a54ab1c9490000d04ab1c949ad000000d4ae4ac949cea5b1000000a5d0b14ac949ada145312900000000cfb149ad46cc2aca2900000000cfb149ad46cc2aca29a100000000ca294aa50000d3a200d3a22aa549b100004900d14acf49b1ad000000002a49cea500d84acea5d249aeb1000049cea5d5b1ada1452d413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 127, 255, 127, 382, 127, 127, 255, 127, 127, 127, 382, 127, 127, 255, 127, 127, 127, 126, 382, 382, 127, 126, 382, 382, 127, 127, 127, 127, 255, 127, 255, 127, 127, 127, 255, 255, 127, 127, 255, 127, 127, 127, 255, 127, 119, 127, 119, 119, 127, 119, 119, 127, 119, 119, 119, 119, 127, 119, 119, 127, 126, 126, 126, 126, 382, 126, 127, 127, 126, 126, 382, 127, 127, 127, 126, 382, 127, 127, 126, 127, 126, 382, 127, 127, 127, 126, 127, 500, 500, 351, 351, 351, 351, 351, 351, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 407, 414, 478, 415, 351, 351, 351, 351, 415, 471, 478, 415]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_24.zip asks9_24).drop 24) [0xcc42950000cb294a00cc420000ce46adcf2acb294a953dc945cd493eca41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 127, 127, 95, 127, 31, 31, 415]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_24.zip asks9_24).drop 25) [0xd145cf3d9542000000ce95893d00003d0000d089b1d145cf3d954231000000ce95893d00003d0000d089b1d145cf3d9542cb2a2d000000ca2d0000d4c949b14ad145319500cd39ce95893d00d1450000cd3989d1453d0000d4c949b14ad089d145cf3d9542293e00d2490000d3d14546cc2ed2493e31000000d346d249960000d346d24900d346d249399689d53dd1453ecb2a2d000000d64ac9499600d64ac94900d346d64ac9499689d53dd1453e2941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 223, 191, 415, 415, 254, 191, 478, 191, 415, 415, 253, 415, 500, 191, 191, 287, 287, 287, 287, 63, 127, 311, 287, 287, 446, 191, 350, 350, 350, 318, 287, 446, 191, 350, 350, 350, 318, 287, 438, 374, 374, 415]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_24.zip asks9_24).drop 26) [0xd14146d0450000000000cd9542a13dd141d04546490000d04500000000c949ae4ad0454600004500000049cda146d04542953dd1413e2900d0450000450000000000ccada146294ad045000000cfad460000ccadcda146294ad04595423dd14100d1410000000000cd4295a1ae00c9290000c929ae0000cbadc929aecd9542a13dd1413e46d0454931000000000000cda149429546d0450000000000cead42a14a000000d2cbad42a1ae49d0454600000000c929ae4946d0450000490000ca294a00c92949cda146d04542953dd1413e2d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 191, 255, 127, 127, 63, 383, 319, 383, 287, 159, 383, 351, 319, 63, 127, 383, 191, 287, 319, 351, 383, 415, 95, 383, 63, 383, 191, 319, 351, 191, 383, 415, 127, 63, 127, 126, 127, 127, 351, 63, 383, 95, 127, 319, 319, 287, 183, 183, 375, 311, 311, 343, 383, 127, 383, 407, 415, 215, 63, 191, 159, 127, 245, 127]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_24.zip asks9_24).drop 27) [0xcd89cfa13d95000000d1a245cea1950000d089d2a100d34ac9494596cc953d41423e31290000000000cb2aca293d950000cb2aca29950000cb2aca2996cc953d41423e2d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [510, 383, 510, 383, 510, 383, 383, 383, 479, 255, 447, 383, 447, 447, 383, 447, 383, 383, 383, 479, 503, 510]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_24.zip asks9_24).drop 28) [0xc94500ca4a29cb49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_24.zip asks9_24).drop 29) [0xc9] = true :=
  by decide +kernel

private theorem part30 : Tree.checks ((pack9_24.zip asks9_24).drop 30) [0xd14900003d000000cd2eadd1493e000000b1d045cd2eadd1493d8d3100003d0000ce32ca313e00d149d04500000046d149b1d045ad3d8dcc2a2d00c92d000045d24ad1493100c92d000045d24ad149313d00000045d24ad149c92d00d045d24ad149313e0000add045d24ad1493d8d29000000cc2ab12d0000d2d149b14a29d045000000000046d149b1310000d546cc2ab12d00000049d2d149b14a293ed0458dcf3d420000d43e8dcb3dd1490000d3d045ad46cd2ed14900cd2ed149d43e8dcb3d3100d149d346d045000049d346d045d43e8dcb3dcc2a2d00d346d24ad045d14900d346d24ad045d149d43e8dcb3d2941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 222, 223, 222, 476, 220, 221, 469, 468, 31, 31, 31, 30, 31, 30, 63, 31, 278, 287, 31, 95, 286, 95, 286, 63, 127, 31, 23, 31, 287, 31, 95, 279, 31, 95, 279, 62, 63, 62, 63, 278, 287, 286, 286, 60, 63, 62, 284, 31, 287, 286, 286, 308]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_24.zip asks9_24).drop 31) [0x3d4200008d003d4131290000003d4200008d003d412d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 223, 479, 223, 127, 127, 223, 223, 479, 223, 127, 127, 247, 254]) (by decide +kernel))

theorem certified9_24 : Tree.Certified (pack9_24.zip asks9_24) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

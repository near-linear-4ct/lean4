import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_1
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_61.zip asks9_61).drop 0) [0xcc2a2d000000cf7dce413a3e290000cc2a2d0000a10041000000ad0000adcb41a14245290000a100410000a5000000ad000041d0ada1b14945000000000000d0b149ad4642a1cb4100000041000041ad000000d3ae49d2a5b10000a5d5b1adcb41a14245cc2a2d0000b100490000000000d1ad464ab1c94942a1cb410000ad000041c9490000b10049cb41ad000000d4ae4ac949d2a5b1000000a5d1b14ac949adcb41a14245293a3d0000cc2a2d0000b100490000a5000000a5c9494ab14529cd3eca3d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [175, 175, 191, 175, 175, 175, 175, 191, 430, 427, 127, 127, 127, 127, 255, 127, 127, 127, 127, 127, 127, 383, 383, 127, 127, 255, 127, 383, 127, 127, 127, 126, 126, 382, 127, 127, 382, 382, 382, 382, 382, 127, 126, 382, 382, 383, 382, 378, 378, 378, 378, 250, 250, 250, 378, 378, 379, 367, 367, 367, 367, 367, 367, 367, 367, 494, 491, 399, 431, 431, 430, 427]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_61.zip asks9_61).drop 1) [0xcb45c941ca3dcc39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_61.zip asks9_61).drop 2) [0xcd4541000000d4453acb954200cb9500d22dd0293acd45413d000000cc953ece45420000c92a2d00ca7d2900d32dd1293ecd4541cf3d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [426, 399, 430, 427, 303, 431, 303, 426, 399, 303, 303, 303, 431, 431]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_61.zip asks9_61).drop 3) [0xc93d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_61.zip asks9_61).drop 4) [0xcf454100cb95d13a3d000000d3a1450000000000cd95294a00c92949a14600cd9500c92949d3a1453e42d24100000000c929ae4946d0450000d4294a00c92949000000d44a29960000cb959600cead00ceadca2a2dd4294a460000c9299600d5aeccad0000cb9596d5aeccad2dc9294649a1d04542d2413d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 383, 123, 127, 383, 254, 250, 127, 383, 255, 127, 383, 191, 191, 255, 63, 383, 319, 383, 175, 303, 175, 303, 175, 127, 431, 319, 431, 431, 431, 463, 431, 431]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_61.zip asks9_61).drop 5) [0xca2a2d000000000000cdaeccadb14ac949a24500000000cb45ad460000ccad46cb45b14ac949a196ce4129423d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 255, 255, 255, 255, 255, 255, 447, 447, 383, 510, 507, 383, 495, 495]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_61.zip asks9_61).drop 6) [0xca4a2900c929493d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 447, 447]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_61.zip asks9_61).drop 7) [0xc92a2d00000000b10049a1410000a10000a141a5293d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 383, 383, 383, 255, 255, 255, 383, 383, 510, 507, 447, 447]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_61.zip asks9_61).drop 8) [0x49000049c941452d00000000003e95469900cec9414245297dcf3d3a0000ca412d0000000000953eca41464a29cc49cb45cd3d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [175, 191, 191, 111, 239, 239, 235, 431, 431, 431, 431, 367, 431, 239, 239, 239, 239, 491, 463, 463]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_61.zip asks9_61).drop 9) [0xca2a2d00cb7d293d3a0000ca2a2d000000000095993e420000ce993ecf4541290000009900cd9941cf45ca2a2d0000000000adc949b14a9500cc9599000000b14ac949d04641cf45293d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 447, 191, 191, 191, 255, 447, 446, 446, 446, 506, 431, 431, 431, 431, 431, 431, 447, 494, 491, 463, 494, 491, 495, 495]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_61.zip asks9_61).drop 10) [0xc9] = true :=
  by decide +kernel

private theorem part11 : Tree.checks ((pack9_61.zip asks9_61).drop 11) [0xcc423a3d0000d6d34546d4493a4100000000d242893e0000cf3ed3458939ca2a3a000000000000000049adb1d345358a7d00d08acb8939ca2acc423a3d000000000049d646d3458ace893e000049d646d345000049d646d345cd7dce3e8939c93d3aca2a412d00000000d3454200d17dd242893e00d3450000cd7d4acf3ed34589393a0000000045d54ad4498a00000045d54ad44900d345d54ad449358a7d00d345d54ad44939cc423a3d00003d0000d17d8900d646d34500d54ad646d3458ad449ce893e00d646d54ad345d44900d646d54ad345d449cd7dce3e8939c93d3a4129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 239, 463, 463, 463, 463, 127, 127, 95, 127, 367, 95, 127, 367, 463, 287, 127, 303, 351, 303, 287, 335, 463, 222, 223, 238, 239, 238, 239, 494, 462, 494, 366, 126, 126, 126, 127, 350, 367, 350, 463, 318, 366, 350, 366, 335, 463, 251, 491, 378, 463, 378]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_61.zip asks9_61).drop 12) [0xd07d463e8900000000450000cdadaed14549ce7d468939000000cca1cf893ed3394641000000d5290000ca2a2dd529d4ad424a46d145000000cb89aed642c92946d14549d2413d3a] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 383, 383, 127, 379, 127, 127, 383, 431, 463, 383, 351, 383, 351, 351, 383, 431, 479, 383, 415, 415, 495]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_61.zip asks9_61).drop 13) [0xca2a2d00000000cd4a46b1cb45c9498acc39293a3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 495, 510, 507, 495, 383, 383]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_61.zip asks9_61).drop 14) [0xc92a2d00000000ca41cb39893e000000a1410000ad0000ad0000ada141453d3a29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 383, 383, 383, 383, 383, 383, 383, 383, 479, 447, 447, 495, 510, 507]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_61.zip asks9_61).drop 15) [0xcf39000000cb95893acf393d0000cf393dc929490000caad4a00cf39ce3d2d00cf39ce3d00cd42cf39ce3d4a2900cf39ce3d00cf39ce3d2dc9294945cc41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [175, 175, 415, 191, 175, 250, 251, 191, 191, 63, 191, 463, 191]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_61.zip asks9_61).drop 16) [0xcf89393ecd3d95420000000000000000b1ad46d24989393e0000ce96cc95890000d546d2498acb89d145393d3a41ca2a2d000000cb89393d0000000000d345893e39000000d08acb897d393d3a000000cf89393ecd3d954200000000d1453a8900d14500d44ad145c94989393e0000d44ad145c9493a3d4129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 495, 255, 431, 431, 495, 495, 415, 431, 431, 447, 319, 351, 351, 319, 319, 447, 319, 479, 319, 319, 319, 255, 431, 478, 494, 254, 254, 254, 255, 494, 494, 415, 495, 431, 431, 447, 382, 382, 506]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_61.zip asks9_61).drop 17) [0xd34146cd45ad4a000000d2a1410000d1a142d0414546490000000000cf95a1423d000000ca39893dd2a14146000000d1a13900d595d1a13d42d04145000000000000ca893942a13d000000ca39893dd2a14100000000ca39893dd1a142d0414546492d00000000d045893e41000000d045410000ce95460000ce954245000000ce95c9494ad2a146d04541893e39000000cc9500cc95d1a14542890000450000000000cf954ac949a1468aca890000ca894ad1a1c949d59545423900004900000000d4a24ac9498a390000d696cb954ac949ca3989d2a146d045413d293a] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [319, 255, 191, 255, 447, 447, 127, 127, 319, 255, 319, 255, 447, 383, 447, 319, 319, 415, 415, 447, 431, 319, 255, 383, 351, 447, 319, 383, 431, 431, 415, 431, 495, 479, 415, 191, 191, 191, 319, 191, 191, 191, 191, 191, 127, 255, 191, 255, 127, 127, 319, 383, 191, 191, 191, 127, 255, 383, 127, 255, 251, 319, 251, 251, 255, 251, 255, 506, 506, 495]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_61.zip asks9_61).drop 18) [0xc9] = true :=
  by decide +kernel

private theorem part19 : Tree.checks ((pack9_61.zip asks9_61).drop 19) [0xca45420000c92a2d00cc4aca45cb492941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 510, 507, 447, 383]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_61.zip asks9_61).drop 20) [0xc9] = true :=
  by decide +kernel

private theorem part21 : Tree.checks ((pack9_61.zip asks9_61).drop 21) [0x810039cd2a2d000000ce2eca2dc9493a81cb3929423d00cf3ecc3d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [351, 491, 495, 495, 494, 494, 495, 506, 383, 351]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_61.zip asks9_61).drop 22) [0x81ce393e0000008100392d00000000cd2eca2dcc413a81cb394a290000008100392dc929493d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [239, 239, 495, 251, 491, 495, 495, 255, 239, 239, 495, 251, 431, 495, 415]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_61.zip asks9_61).drop 23) [0xcc2a2d00000000b100490000a5000000a5c9494ab145398129000000ce413a81cd393e0000cc2a2d0000a10041000000ad0000adcb41a142452900000000a10041000000ad0000adcb41a14245cc2a2d00000000b1004942a1cb4100000049000041ad00000049d0a5b10000cfb14ac949adcb41a14245293a81ca393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [111, 127, 111, 111, 127, 367, 367, 111, 111, 367, 111, 111, 127, 383, 367, 366, 366, 366, 366, 367, 366, 366, 367, 490, 495, 367, 367, 367, 367, 367, 367, 367, 367, 494, 491, 399, 495, 431, 159, 159, 191, 159, 159, 159, 159, 191, 399, 399, 414, 411]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_61.zip asks9_61).drop 24) [0x81393e4a2900c92949cc45ca41cb3d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 175, 175, 191, 191, 191, 191]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_61.zip asks9_61).drop 25) [0x81393d00ce4500000081393d41000000cd3e95420000810000cb95d145420000cb95d1454281393d0000000081393ece4500008100d046cf49ce4500d046cf49ce4581393dca2a412d000000cd42953e0000810000cb95d145420000cb95d1454281393d0000008100cc9500cc9581393e00008100d24ac94900d24ac94981393dce454129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [239, 239, 431, 431, 399, 399, 431, 431, 415, 303, 303, 303, 303, 431, 431, 319, 287, 415, 239, 239, 494, 494, 430, 430, 446, 415, 303, 303, 303, 303, 431, 431, 415, 287, 319, 490, 490, 490, 442, 490, 490, 427, 442]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_61.zip asks9_61).drop 26) [0xd34146cb45ad4a000000d2a1410000d0a142ce414546490000000000000081393da142000000cf393dd0a142450000000081393dd2a1ce4541460000000000000081393d42a10000000081393dd2a141000000cf393dd0a142ce414546492d0000ce45410000008139000000008139ce454641000081cc39cd41953e0000810000000000d4ca9596c949464aa1cf45420000d14ac94946ce45410000000000d4ca9596c949464aa1cf45420000d14ac94946ce454181393d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [239, 367, 383, 367, 255, 431, 431, 239, 367, 383, 367, 255, 431, 431, 495, 495, 431, 495, 463, 463, 415, 383, 463, 463, 415, 415, 415, 191, 191, 319, 239, 239, 191, 191, 239, 239, 191, 191, 127, 255, 255, 239, 239, 191, 191, 191, 191, 383, 239, 239, 191, 191, 255, 383, 255, 251, 319, 251, 251, 255, 251, 255, 506, 506]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_61.zip asks9_61).drop 27) [0xcdad41462d000000ccadce41464a2900000000cbad41462dc9294900cf4100cf414900ca2acf410000810000003e8139cf41492d00000000d042003d3a8100003dd0420000003dd0423e8139c9494acf412945] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [431, 447, 447, 431, 447, 495, 447, 495, 495, 255, 239, 447, 239, 239, 495, 255, 251, 251, 127, 255, 255, 251, 127, 127, 255, 127, 255, 255, 251]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_61.zip asks9_61).drop 28) [0xc92a2d0000810000000000459941003e813929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 447, 447, 447, 447, 495, 495, 495, 510, 507]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_61.zip asks9_61).drop 29) [0xc9] = true :=
  by decide +kernel

private theorem part30 : Tree.checks ((pack9_61.zip asks9_61).drop 30) [0xca2a2d000000cc89cd453e42290000ca2a2d00d046ce49cd452900d0cd4546ce4900ce49d046cd45ca2a2d00cf4ad046cd45ce49293e410000ca2acb422d000045cf4ace49cb4229c9413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [95, 127, 350, 474, 255, 254, 251, 223, 478, 475, 287, 351, 351, 350, 347]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_61.zip asks9_61).drop 31) [0xceadcc4500000000caa1cb89a22dc929aecc4549463e4100000000cfad424a46cc450000d042c92946cc4549cd413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [223, 383, 351, 351, 127, 383, 415, 255, 475, 383, 351, 383, 479, 479]) (by decide +kernel))

theorem certified9_61 : Tree.Certified (pack9_61.zip asks9_61) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

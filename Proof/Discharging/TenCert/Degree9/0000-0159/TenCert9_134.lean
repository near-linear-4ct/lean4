import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_4
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_134.zip asks9_134).drop 0) [0xce953e4100000000cb9500cc96c995417d3a3500cf95000000cd7e35ca7d96c99541393d36424929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479, 383, 383, 383, 383, 503, 479, 503, 383, 447, 383, 503, 383, 509, 509]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_134.zip asks9_134).drop 1) [0xcd897d3a3d350000cc8900cf8acb893d7d0000d07eca7d89000000ce7100d172c971318acb897eca7d3d35393e364929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 447, 503, 479, 447, 447, 447, 503, 447, 503, 479, 447, 503, 447, 503, 255, 255]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_134.zip asks9_134).drop 2) [0x75000000c96a31003a7535652d0000650000652d692949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 507, 507, 503, 503, 503, 503, 503, 503, 507, 507, 255, 255]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_134.zip asks9_134).drop 3) [0xb10000b10000b1a5454929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 255, 255, 255, 509, 509]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_134.zip asks9_134).drop 4) [0x75000000c96a317535652d0000650000652d6945492941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 507, 507, 503, 503, 503, 503, 503, 507, 507, 447, 509, 509, 447]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_134.zip asks9_134).drop 5) [0xcca1464100caa100cba2c9a14145424929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447, 447, 255, 447, 447, 509, 509]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_134.zip asks9_134).drop 6) [0x9900008d3d000000990000990000998d3d46414929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447, 447, 447, 447, 447, 255, 447, 447, 447, 447, 509, 509]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_134.zip asks9_134).drop 7) [0xc93d493929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 509, 495, 509]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_134.zip asks9_134).drop 8) [0xcb89393eca3d9542000000000075000000310000c99596007e75cc45463589393ecd3d414929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 479, 479, 503, 503, 255, 503, 503, 495, 495, 447, 447, 447, 447, 383, 383, 509, 509]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_134.zip asks9_134).drop 9) [0xd7893e3900d389da393da14100cf59ccad453a462a490000000000d5a14a4100000000d295a13d4200000000d189953e390000d64aa2cba13d4145463a0000000000d195893e4100000000cba14541000000d195ae460000d1954245000000cd7daed195d4a100cd7dccadd195454641893e390000000000ce9589000000ccadaed2958aca893942a146000000d0a1890000c97d35ccad39d9954245d8413d3a4929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [351, 351, 415, 415, 319, 319, 383, 447, 415, 447, 319, 191, 383, 351, 415, 383, 383, 351, 447, 319, 383, 383, 431, 431, 431, 415, 463, 495, 479, 415, 495, 253, 253, 493, 381, 415, 493, 381, 253, 381, 383, 253, 253, 253, 255, 495, 508, 431, 431, 447, 431, 253, 253, 495, 255, 509, 509]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_134.zip asks9_134).drop 10) [0xcb893e4100cb89ce413d7d3a35000000000000cc8995424500cda10000c9357dcf954541463e00000000ca89a1460000c9357dd0954542ce413d39364929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479, 447, 255, 383, 447, 479, 479, 447, 447, 383, 447, 447, 383, 447, 447, 447, 479, 447, 503, 479, 503, 503, 509, 509]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_134.zip asks9_134).drop 11) [0xc9ad294a0000000000592a5d2e000000325d0000d45931d15d2a2d0000000000000075cf397136d7352f59310000d55e5900ca595d0000007500000000cc898d3d0000d08900ce893d3e4175cf713936d835312e0000003100000000003d89000000893e418d3100cb317571320000da363200000000008d00cc8d3d890000003dd0ce3d893e41377100008d000000450042cc898d3d0000d08900ce893dcf71d3753e41363139000000003a7500d939d2753259cd5dd631352d2949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [501, 501, 501, 503, 509, 471, 471, 479, 479, 351, 351, 479, 479, 479, 471, 471, 471, 471, 471, 471, 471, 503, 503, 503, 503, 503, 471, 471, 479, 471, 471, 471, 471, 503, 503, 503, 503, 471, 471, 479, 471, 479, 471, 503, 503, 503, 503, 509, 509, 509, 501, 501, 501, 501, 509, 509, 509, 253, 253, 253, 253, 509, 253, 253, 509, 253, 509, 254, 255, 255]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_134.zip asks9_134).drop 12) [0x46b10000b10000b1a54500000000c9a14146a500005d00000000003a7535000000000000c9a14146a52b31325d2d00000000c9a14146a52ab100000000000000368939003ead41a10000c9a141a50000005d00000000003a7535000000000000368939003ecaad4131325d2da1000000000000368939003ecaad41a12a00005d00000000003a7535000000ad0000adc9a14131325d2d0000ad0000adc9a1412aa5b14549] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 127, 127, 127, 381, 381, 381, 381, 509, 501, 501, 503, 501, 509, 509, 509, 127, 223, 223, 479, 223, 127, 255, 381, 477, 471, 479, 477, 381, 509, 501, 501, 503, 501, 509, 509, 509, 127, 127, 127, 127, 223, 223, 479, 223, 255, 383, 255, 127, 127, 255, 255, 381, 381, 253, 253, 509, 509, 501, 501, 503, 501, 509, 509, 509, 127, 127, 255, 255, 255, 255, 255, 255, 255, 255, 255]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_134.zip asks9_134).drop 13) [0xcaa141450000000000d629a14641000000c93d95414542000000d0a14146cd45ad4a00000000000000005d00e2350000dc71e2353639312e00cbadcf952dae29a146000000d5a229000000003d003a35000036d8357175000000003d003a753500d22900007500d775352e71310000000000e08e893a3d00d4cbad3d0000cbad3edf3d898daecc952d00d4cbad00d4cbaddb8a8d00002d00000029002e0000d4cbadd2292a372d7131d4cbad36d98d893daecc9539a1464100000000005d00e2350000dc71e2353639312e00cbadd3952da22900ceaecf95cbada1000000005d00e2350000dc71e2353639312e00003500da5d000075e135313200da5d0000dc71dd75e1353631392d290000000000008d893a0000db8a8dde8939963dceaed195cbada2caa141454249] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [351, 479, 351, 351, 351, 479, 383, 383, 439, 439, 445, 439, 439, 445, 439, 503, 439, 503, 439, 445, 445, 445, 191, 383, 319, 439, 503, 439, 445, 445, 445, 447, 191, 501, 503, 503, 501, 509, 503, 503, 503, 479, 383, 351, 479, 479, 479, 479, 479, 479, 383, 503, 503, 503, 509, 503, 471, 471, 503, 503, 503, 503, 503, 471, 471, 503, 503, 191, 191, 127, 319, 439, 503, 439, 445, 445, 445, 383, 191, 447, 383, 447, 191, 191, 255, 382, 382, 382, 254, 191, 255, 127, 383, 254, 254, 254]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_134.zip asks9_134).drop 14) [0xca29c945ad4a000000a1000000a29941ae0000990000008900000000002d71310036893900959941454946] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 479, 503, 503, 503, 503, 479, 479, 479, 447, 447, 447, 447, 255, 447, 447, 255, 383, 255, 510, 510, 383]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_134.zip asks9_134).drop 15) [0xca29c945ad4a00000000cba24129000000cd994229cf41a1ae00000000cc9942952900d042a1ce414549463d39] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447, 447, 447, 255, 447, 447, 255, 255, 255, 255, 383, 255, 510, 510, 383, 495, 495]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_134.zip asks9_134).drop 16) [0x9500009500009541a1293d3949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447, 447, 447, 447, 447, 255, 495, 495, 255]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_134.zip asks9_134).drop 17) [0xca41cb39893e000000000000005d00ce5d2d5932000000d159d45dd32d75d2712e31357d00005d00cf5d2d000000cd7e3500d159d45d00d059cf5d2d7d2e31418a00cc8ac9890000cc8ac9892e31393d3a2949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 509, 495, 509, 509, 479, 479, 509, 509, 509, 509, 509, 503, 509, 509, 509, 509, 509, 503, 479, 479, 495, 479, 447, 447, 495, 255, 255]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_134.zip asks9_134).drop 18) [0xca41cb39893e0000000000ad457d0000a10000a10000a1ad45418a00cc8ac989393d3a] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 383, 383, 383, 383, 383, 383, 383, 383, 383, 479, 495, 479, 447, 447, 495]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_134.zip asks9_134).drop 19) [0xcb95a13d464100000000d5a1953d4200000000e2893e390000de8900e48aca89393a3da2cca14145000000000000e0893e39a100cb9500d996cb95a13d464100000000d595a13d4200000000d495893e39000000d8890000e4a2cca18aca89393a96cb953d414500000000d6a1423d00000000d495893e390000ca8939d1293dd6a14146d045ad4a000000000000cca145d495893e41000000cca1454100000000d5a1954245000000e18aa1460000e58aa2cca14541000000d495ae460000e6a1d4954245000000ce7daed4950000ce7daed495dda229e0a100ce7dd49500cdadce7dd49529e2a2cca1454641893e3900000000d5a1954542000000d996cb95a14600000000db7d96cb958aa2cca1454100004500000000cdadaecf95a14600cdadcf95dfa1454200cb9500d896cb9500d896cb95dda229daa14600d37dcdadd896cb954541890000ca890000ca89ae0000dccdadaed5958aca8942a14600ca8900d2ae00d78aca89c9357dcdade795424500cb9500000000cdad0000e37e35d77d96aecb95a20000d77d0000e37e35d77d96aecb95dda2298aca89e8a146000000d2ae96cdadcb95a2cca100cdad00d2aecdad96cb9500d77dcdad0000e37e35d77dd2aecdad96cb9529e4a2cca18aca894541393d3a49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [287, 287, 287, 63, 63, 303, 303, 431, 159, 159, 159, 127, 159, 159, 63, 127, 191, 431, 127, 287, 351, 319, 383, 431, 319, 383, 191, 127, 351, 159, 159, 127, 287, 287, 383, 191, 127, 319, 319, 399, 399, 431, 431, 399, 431, 63, 431, 399, 431, 447, 287, 159, 159, 383, 159, 383, 127, 287, 319, 287, 383, 383, 431, 431, 431, 431, 127, 431, 287, 447, 431, 415, 415, 415, 399, 399, 431, 415, 399, 463, 191, 191, 63, 191, 447, 191, 191, 127, 63, 127, 63, 366, 366, 463, 382, 382, 366, 287, 366, 382, 126, 382, 383, 382, 126, 303, 319, 303, 63, 127, 126, 175, 175, 239, 175, 191, 175, 254, 254, 126, 126, 127, 126, 254, 126, 255, 127]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_134.zip asks9_134).drop 20) [0xcb29ca45ad4a000000000000d1969900d29ace99953e0000d03900007d00007d00007500002e7d71313599cf953d41a1000000005d00cd5d2d5932000000710000710000717d352e3129ae00ccaec9ad454946] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 503, 503, 503, 503, 503, 503, 509, 509, 509, 509, 509, 503, 503, 509, 495, 495, 503, 495, 503, 503, 495, 447, 447, 447, 447, 447, 255, 255, 383, 255, 510, 510, 383]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_134.zip asks9_134).drop 21) [0x5d00c95d2d5932000000710000710000717d352e312949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 503, 503, 503, 503, 509, 509, 509, 509, 509, 503, 255, 255]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_134.zip asks9_134).drop 22) [0x71000000710035327d00000071000071000071357d2e3129413d49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [503, 503, 503, 503, 503, 503, 509, 503, 503, 503, 503, 503, 503, 255, 479, 479, 255]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_134.zip asks9_134).drop 23) [0xa10000a10000a1ad45413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 383, 383, 383, 383, 383, 479, 479]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_134.zip asks9_134).drop 24) [0xcba141450000000000ca953da14641000000ca3d95414500000000d895423d000000d0293d3ed4a14146cf45ad4a0000000000d3a19542450000000000ccad42a1ae0000ccad4245460000450000d3a146000000d68a3929cd89d3a14542953d00000000d28929950000ccadaece95a10000c9398900000000818a3900c93989290000ccadaed796ca95a13d4600ccad0000d28929d5a2cba19500ccad0000890000007100000029002e7131007d8139cba1d1aeccad96ca953d45413e49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [367, 375, 381, 509, 375, 375, 503, 367, 495, 319, 351, 447, 191, 351, 351, 383, 495, 431, 431, 447, 447, 495, 191, 351, 383, 447, 191, 415, 127, 447, 447, 191, 191, 383, 319, 319, 351, 319, 351, 319, 191, 383, 383, 415, 479, 447, 415, 479, 255, 191, 447, 127, 383, 127, 255, 382, 382, 382, 382, 382, 254, 255, 127, 254, 254, 254]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_134.zip asks9_134).drop 25) [0x65ca5d2ec92d413529313d49] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 509, 509, 479, 507, 255, 507, 479, 255]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_134.zip asks9_134).drop 26) [0xa10000a10000a1ad4541353d31] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 383, 383, 383, 383, 383, 479, 507, 479, 507]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_134.zip asks9_134).drop 27) [0xd0653532000000000000d4a14146cf45ad4a0000000000d3a14600cd89d3a14542953d000000ce95a1000000c939892900d796ca95a13d460000d6a2cba1950000d2aeccad96ca953d4541493e0000000000d3a195424500000000000000ccad2942a1ae49000000ccad42494546000045db42953d000000000000d93989a1ae490000ccad494546dc9500000000d129ad00ca95d4ada14a0000c9398900d8a200d8a2c93989290000ccadaed796ca95a1494600ca9500cba1cf4aad00ccad000000da8a39a2d589cba1d2aeccad96ca9549453d413e3531] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [319, 319, 319, 351, 254, 382, 351, 383, 191, 191, 191, 191, 382, 255, 254, 254, 127, 351, 351, 415, 415, 415, 383, 351, 383, 319, 319, 351, 319, 351, 351, 223, 319, 191, 383, 127, 383, 415, 479, 447, 415, 479, 379, 475, 443, 475, 475, 443, 443, 251, 475, 443, 127, 443, 191, 383, 443, 475, 475, 251, 251, 255, 506, 506, 479, 499, 507, 507]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_134.zip asks9_134).drop 28) [0x7d00007d00007d89393531] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 495, 495, 495, 495, 507, 507]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_134.zip asks9_134).drop 29) [0x7d00007d00007d3989423531] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 495, 495, 495, 495, 495, 447, 507, 507]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_134.zip asks9_134).drop 30) [0xcd39ce3171360000000000d1a146cc45ad4a000000000000000000d55a5dd6592ad429722d6500cf72c97131d839a141460000d095cbada10000000000d92ad3292d65000000d78d963dcbadd295397200cf72c97131a2caa1414549423532] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 479, 383, 383, 509, 503, 503, 507, 447, 383, 447, 507, 509, 509, 509, 507, 503, 503, 447, 447, 255, 255, 255, 510, 510, 447, 503, 495, 495, 507]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_134.zip asks9_134).drop 31) [0xcb7136ca357d3a000000cd71313600ce7100000000cc3da5450000a50000a545a172c971313539322949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 383, 383, 383, 447, 383, 383, 507, 507, 507, 507, 495, 495, 495, 479, 479, 507, 255, 255]) (by decide +kernel))

theorem certified9_134 : Tree.Certified (pack9_134.zip asks9_134) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

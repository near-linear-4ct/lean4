import TenMask
import DFlat.Cartwheel.AllWords9
import NineAsksPack9_3
namespace DFlat.Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false


private theorem part0 : Tree.checks ((pack9_100.zip asks9_100).drop 0) [0xc9492a0000007d0000002d00327d35452941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [495, 507, 507, 495, 495, 495, 447, 509, 509, 447]) (by decide +kernel))

private theorem part1 : Tree.checks ((pack9_100.zip asks9_100).drop 1) [0xca2a4900cb4ac949294541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 509, 509, 447, 447]) (by decide +kernel))

private theorem part2 : Tree.checks ((pack9_100.zip asks9_100).drop 2) [0xcd3ecb3d390000cd3ecb3d3900000045d142cc413d000000310000ce693100d032cf31652eca2d35cd3ecb3d394a290000cd3ecb3d39c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [159, 239, 443, 411, 411, 411, 443, 399, 367, 367, 431, 191, 239, 159, 239]) (by decide +kernel))

private theorem part3 : Tree.checks ((pack9_100.zip asks9_100).drop 3) [0xcf3ecb3d390000cf3ecb3d39ce2dcd492a0000d03e4100000000b1004942a1cc4100000049000041ad00000049d3a5b10000d2b14ac949adcc41a142453d0000000000b100490000a5000000a5c9494ab14565d469ca2d2e31000000000000d1a141a5464ab1c949000049000049a500000000d5ae41d2ada10000add6a1a5c9494ab14535cf3ecb3d3929] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [31, 31, 31, 63, 63, 159, 159, 159, 159, 159, 63, 31, 159, 159, 191, 159, 143, 143, 159, 143, 143, 143, 143, 159, 411, 395, 399, 111, 239, 111, 111, 367, 367, 367, 111, 111, 367, 111, 111, 239, 367, 367, 399, 399, 412, 492, 412, 492]) (by decide +kernel))

private theorem part4 : Tree.checks ((pack9_100.zip asks9_100).drop 4) [0xd1393dcf41000000ccadd3423e39d03dcf4145000000ce953e3900d1393dcf410000d34200cb2accadd3423e39d03dcf4145490000d3424500004900ccadd342450000ce954ac94900000000d2652eca2dd431c9494a35ce95ccadd342453e390000cdad00314ac949d045d1393dcf4129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [175, 47, 191, 283, 315, 63, 271, 31, 191, 287, 159, 159, 431, 431, 61, 159, 175, 175, 63, 191, 191, 61, 157, 175, 175, 189]) (by decide +kernel))

private theorem part5 : Tree.checks ((pack9_100.zip asks9_100).drop 5) [0xcf953e3900000000cc9535d54542393d000000cd95d1453e390000d14500d346d24900d346d24981d14539353d41000000cf953e390000000000adb1d54542393d000000d3463e39d1450000d14500d3d1454639353d41cb2dca492a0000000000ce954a45420000d04245cf953e390000cc9500d8c9494acc95454200000045d4c9494a00d545d4c9494a813500cc9500000049d4c949b14acc9535d54542393d00000000d6b14ac94935000000d6b14ac949310000d346d6b14ac94935cd953e39d14500d74ac94900d44ac94900d346d44ac9493539d1453d4129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 239, 175, 191, 159, 143, 159, 399, 159, 191, 399, 431, 63, 63, 63, 303, 63, 47, 63, 303, 63, 303, 303, 287, 287, 287, 191, 415, 319, 431, 252, 428, 492, 189, 413, 431, 188, 191, 191, 316, 428, 285, 413, 431, 252, 237, 428, 492, 412, 412, 429, 316, 429, 316, 428, 285, 413, 431]) (by decide +kernel))

private theorem part6 : Tree.checks ((pack9_100.zip asks9_100).drop 6) [0xca2ac92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [509, 255]) (by decide +kernel))

private theorem part7 : Tree.checks ((pack9_100.zip asks9_100).drop 7) [0xd24541000000450000454146cf953e3900000000d3a1450000d5a146d245414200000000000000cb2dd0ad2a4a9646a14200000000d9a22a4ad5a14641d14539353d000000d5a1410000d3a142d24145003d00000000d3a14500d5a1d24541423d00000000d796cc953d42a1000000d8aecdada23dd5a1410000d13dd3a142d24145393546ca2a490000d24541000000d3a142450000d5a146d2454100000000c949ae4a460000c949d3a14245000000c9494ad5a1d2454641cf953e39000000000000d7cc953996c949464aa10000d6a24ac949d3a145420000d44ac94946d245410000000000d7cc95003196c949464aa10000d6a24ac949d3a14500d4c9494a000049d546a1d245414200000000c949ae4a46d14500000000d7cc954681964ac949000000cc9546960000cc9596c94900ceadd7cc9596c949464aa1d1454200d44ac94900d5a1cc95d44ac94946d2454139353d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 255, 383, 127, 383, 127, 255, 383, 63, 175, 127, 255, 319, 383, 383, 383, 111, 111, 191, 431, 191, 431, 319, 303, 191, 431, 431, 239, 367, 431, 239, 431, 367, 367, 239, 431, 431, 287, 127, 383, 287, 319, 287, 383, 127, 383, 415, 319, 415, 447, 415, 431, 431, 189, 317, 125, 253, 189, 125, 189, 63, 191, 175, 175, 175, 431, 493, 493, 175, 319, 175, 175, 253, 253, 253, 253, 127, 252, 253, 253, 127, 127, 191, 127, 175, 127, 175, 175, 319, 493, 349, 349, 349, 63, 127, 413, 413, 493]) (by decide +kernel))

private theorem part8 : Tree.checks ((pack9_100.zip asks9_100).drop 8) [0xca492a00000000cd953e39000000000000000000d0aecfadb14ac949a24500000000ce45ad460000cfad46ce45b14ac949a1819600cc96cb954139353d4229] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 255, 255, 255, 255, 255, 255, 255, 255, 255, 447, 447, 495, 383, 495, 495, 479, 479, 495, 383, 509, 509]) (by decide +kernel))

private theorem part9 : Tree.checks ((pack9_100.zip asks9_100).drop 9) [0x4900000000310000cb3265cc312eca2d81c9494a2935393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 507, 507, 495, 255, 255, 255, 495, 447, 447]) (by decide +kernel))

private theorem part10 : Tree.checks ((pack9_100.zip asks9_100).drop 10) [0xc92d2a00000000b10049a1410000a10000a141a52935393d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 383, 383, 383, 255, 255, 255, 383, 383, 510, 509, 495, 447, 447]) (by decide +kernel))

private theorem part11 : Tree.checks ((pack9_100.zip asks9_100).drop 11) [0xd0ad41460000000000cdadcc2d4a2a393500d43d000000d64a2a3e003d0000da95d799d43d3e00cc2dd64a2a353941450000cead00cb2acead4146000000000000d3993e42d43d813935cb2a00d43d00d799db3ed43d39cb2a414549000000d0ad41460000000000dc652eca2dd93181353900000000000099953e3935cfadd14146c9494a00000000959942d43d0000d5ca2d652e000000d295d3993e42d84131d43d00000000d3993e42d43d8100d79900003100d831d5652eca2dda95d799d43d3e4100dd3200dd32d5652eca2dd9314ac94935394529] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 187, 187, 251, 191, 191, 191, 191, 239, 447, 431, 431, 491, 491, 431, 431, 431, 431, 63, 63, 63, 191, 111, 111, 123, 251, 111, 111, 111, 127, 255, 255, 445, 493, 189, 191, 191, 237, 237, 237, 125, 127, 127, 252, 189, 189, 493, 237, 237, 429, 493, 252, 253, 253, 237, 237, 125, 253, 127]) (by decide +kernel))

private theorem part12 : Tree.checks ((pack9_100.zip asks9_100).drop 12) [0xcb49cc2d2a00000000000000000095993e42000000459900d199d8453e4139003d65d069ca2d2e31000000003a950000cd9995410000d5c9494a42453d003100000000adc949b14a000000490000d3b14ac949463e4100000041ad00003d00db3ed53d4200d9d53d3e41c9494a45000000490000000099953ecfadc949b14a00000049004699000000b14ac9490000da4ac94995d19900d795ce993d463e410000003d0042000000d295d699d43d3e4b41ad00d53d00db3ed53d4200d699d9d53d3e41c9494a4581393529] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 447, 447, 191, 191, 255, 255, 191, 447, 255, 447, 255, 447, 255, 255, 255, 447, 191, 191, 447, 191, 191, 191, 447, 255, 255, 255, 431, 447, 431, 447, 239, 239, 255, 239, 255, 239, 239, 431, 239, 239, 239, 255, 495, 239, 431, 431, 431, 431, 495, 447, 495, 495, 431, 431, 431, 447, 431, 431, 431, 431, 447, 495, 507, 491, 495, 508, 508]) (by decide +kernel))

private theorem part13 : Tree.checks ((pack9_100.zip asks9_100).drop 13) [0xca2a4900d14ac9490000cc4acba1adc9494529463e4100000000cda142cf4546490000d04ac949cf454629ce413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 383, 223, 223, 255, 477, 223, 351, 351, 477, 477, 383, 479, 479]) (by decide +kernel))

private theorem part14 : Tree.checks ((pack9_100.zip asks9_100).drop 14) [0xca492a000045cb4ac949293d41] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 509, 509, 383, 383]) (by decide +kernel))

private theorem part15 : Tree.checks ((pack9_100.zip asks9_100).drop 15) [0xc9492a0000a10000ad0000ada14529413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [383, 383, 383, 383, 383, 383, 509, 509, 479, 479]) (by decide +kernel))

private theorem part16 : Tree.checks ((pack9_100.zip asks9_100).drop 16) [0xd24a2a96d13d3e414500000000ca2a463e410000ca2a3e00000000d08ad4893996d13dca2a3e414549000000d33d4ac949000000ccadcd9542d13d4a450000cb95cf46c9494a000000d08ad48939ce4ac94996d13d45413e29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [191, 239, 479, 127, 255, 351, 415, 255, 191, 255, 479, 445, 493, 479, 479, 253, 447, 253, 255, 447, 255, 253, 253, 479, 479, 253, 253]) (by decide +kernel))

private theorem part17 : Tree.checks ((pack9_100.zip asks9_100).drop 17) [0xca2d2a00000000cb45cc3d95423e00000000000000cf46b14ac94989390000cdadceb1c9494a459600d14ac949d0453d3e4129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 255, 255, 255, 255, 447, 447, 479, 479, 447, 383, 383, 447, 510, 509]) (by decide +kernel))

private theorem part18 : Tree.checks ((pack9_100.zip asks9_100).drop 18) [0xca2a49000000000000cda146d14542953d0000000000cb89393dcfa14ac949460000cea2cca195d03d45413e29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [447, 479, 447, 447, 447, 255, 383, 447, 383, 447, 479, 479, 479, 509, 509]) (by decide +kernel))

private theorem part19 : Tree.checks ((pack9_100.zip asks9_100).drop 19) [0xca2a4900000000cb3dc949cc4546a1420000008d3d4129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479, 479, 383, 383, 447, 447, 509, 509]) (by decide +kernel))

private theorem part20 : Tree.checks ((pack9_100.zip asks9_100).drop 20) [0xcd95ccad424a2900c9294945000000cf464a2900c929490000d34a2a00000000d08a00893d8d39cb2a49000000d2652eca2d35d131ce4ac949294541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [251, 507, 239, 477, 477, 477, 477, 493, 253, 253, 191, 191, 255, 191, 191, 319, 447, 255, 191, 447]) (by decide +kernel))

private theorem part21 : Tree.checks ((pack9_100.zip asks9_100).drop 21) [0xca492a000000cbadccb1c9494a452941] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 255, 447, 509, 509, 447]) (by decide +kernel))

private theorem part22 : Tree.checks ((pack9_100.zip asks9_100).drop 22) [0xcb413e000045cc42ca413d4a2900c92949] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 383, 383, 479, 447, 255, 255]) (by decide +kernel))

private theorem part23 : Tree.checks ((pack9_100.zip asks9_100).drop 23) [0xcc2dcb492a0000cd39ce413e00000000b1004942a1ca4100000049000041ad00000049d0a5b10000cfb14ac949adca41a142453d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [127, 255, 127, 127, 383, 383, 383, 127, 127, 383, 127, 127, 255, 383, 383, 415, 415, 508, 508]) (by decide +kernel))

private theorem part24 : Tree.checks ((pack9_100.zip asks9_100).drop 24) [0xcb4100cc3dcb414500cb4100ce42cc3dcb414549000000cd393d4ac94900caadce42cc3d45cb4129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [319, 191, 191, 255, 191, 191, 189, 191]) (by decide +kernel))

private theorem part25 : Tree.checks ((pack9_100.zip asks9_100).drop 25) [0xcb2dca492a000000ce3e95420000cc950000d0394acc9545423d0000cd953e00d14ac9493dcf454129] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 415, 447, 319, 255, 319, 319, 447, 319, 447, 508, 508]) (by decide +kernel))

private theorem part26 : Tree.checks ((pack9_100.zip asks9_100).drop 26) [0xca2a490000000000cda14542cc41953e000000000000d2cb953996c949464aa10000d1a24ac949cfa145420000d04ac94946ce45413d29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 383, 447, 255, 447, 383, 383, 255, 447, 447, 447, 447, 447, 479, 479, 509, 509]) (by decide +kernel))

private theorem part27 : Tree.checks ((pack9_100.zip asks9_100).drop 27) [0xcb2a414549000000cc4146c9494a000000cd652eca2dce314ac9494529] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [507, 507, 255, 255, 255, 255, 509, 255, 255, 509]) (by decide +kernel))

private theorem part28 : Tree.checks ((pack9_100.zip asks9_100).drop 28) [0xc9413d] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [479, 479]) (by decide +kernel))

private theorem part29 : Tree.checks ((pack9_100.zip asks9_100).drop 29) [0xca2a3e41454900000049000000cb9542ce3d4a450000cd46c9494a0000cc4ac94996ce3d45413e29] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 479, 255, 255, 479, 447, 255, 255, 255, 479, 509, 479, 255, 255, 509]) (by decide +kernel))

private theorem part30 : Tree.checks ((pack9_100.zip asks9_100).drop 30) [0xca2a4900cb4ac949294541] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [255, 509, 509, 447, 447]) (by decide +kernel))

private theorem part31 : Tree.checks ((pack9_100.zip asks9_100).drop 31) [0xd8a1ad4a00000000da71d03d363aad4546000000d6ad4a0000d3a1d44aad4500d03d0000d6ad4a0000d3a1d44aad45da71d03d363a462900000000000000da71d03d363aae41a1000000da71d03d363a45cd2ac929464900000000d8a1ad4a0000d3a1d44aad45460000000000dfa241dea1aed6ad4a0000000000e0993e4295cc3d4a000000d1a19900e29ae099d1a1953ecc3d41ca2d0000dba241d3a1d44aad45462900000000000000e19699e3953ecc3dae41a100d7aed2ad45cd2ac92946490000000000ce2a2d41a100000000deae41a1ce2d2a0000dca241d92ad8a1ad4a00000000f04295cc3d3ea1000000d1a19900e5a2d1a1953ecc3d410000d141a1ce2a2d0000dba2410000dba241ce2a2dd3a1d44aad454600000031e82eca2d4a000000dcada24100d8ad000000e19699e3953ecc3dd8ad41a1000000e0993ecc3d95000000e9994200000031e82ee0994295cc3d3ea1000000e29ae099953ecc3ddfa2dda141ca2d00003d0000e0993ecc3d95000000e19699000031e82eca2de29ae099953ecc3ddfa241dea1aed6ad4a000000e7653269d571e631e82eca2d00003d0000e0993ecc3d95000000e19699000031e82eca2de29ae099953ecc3ddba241d3a1d44aad45462900c92900000000e0993ecc3d95ae00000000e29ae099953ecc3dae00000000e1969900002d0000007132ea2d65e631e29ae099953ecc3daea24100000000e999420000002d0000007132ea2d65e631e0994295cc3d3eae000000e19699e3953ecc3d00002d0000007132ea2d65e631000000d57169320000d571322d0000e769d57132ea2d65e6319900002d0000007132ea2d65e631000000d57169320000d571322d0000e769d57132ea2d65e631e19699e3953ecc3dae41a1000000e0993ecc3d950000f04200f04295cc3d3ea100d1a1ef3ecc3d41d7aed2ad45cd2ac9294649363900000000d8a1ad4a0000d3a1d44aad45460000000000dfa241dea1aed6ad4a0000d141a1000000eb3169320000ec2e32ed31654aca2d0000dba241d3a1d44aad45462900000000000000e49a95f1993eee3dae41a100d7aed2ad45cd2ac9294649cf3acb3935] = true :=
  Tree.firstCheck (Tree.maskedPasses_sound (masks := [341, 405, 407, 405, 343, 213, 213, 95, 215, 215, 339, 347, 339, 347, 379, 87, 87, 87, 87, 343, 87, 95, 213, 341, 213, 341, 87, 127, 317, 317, 319, 317, 63, 63, 61, 443, 441, 441, 443, 441, 443, 443, 441, 441, 443, 441, 441, 443, 441, 441, 443, 441, 443, 443, 441, 441, 443, 441, 441, 317, 319, 317, 185, 185, 187, 185, 185, 189, 191, 191, 189, 125, 185, 185, 187, 185, 185, 189, 191, 189, 125, 189, 189, 191, 127, 191, 191, 189, 127, 127, 187, 187, 191, 191, 191, 191, 191, 191, 191, 379, 507, 507, 59, 59, 63, 191, 63, 63, 63, 63, 63, 63, 63, 319, 315, 315, 319, 319, 319, 319, 319, 319, 63, 63, 319, 63, 127, 127, 127, 127, 123, 123, 127, 252, 252, 252, 252, 124, 124, 124, 316, 317, 316, 317, 316, 317, 124, 253, 253, 380, 124, 124, 124, 124, 124, 125, 125, 127, 373, 437, 439, 437, 375, 245, 245, 375, 247, 247, 311, 311, 439, 311, 311, 311, 439, 311, 119, 119, 119, 375, 119, 375, 245, 373, 245, 373, 119, 127, 453, 469, 469, 453, 469, 469, 343, 213, 213, 95, 199, 327, 327, 79, 455, 215, 343, 343, 119, 95, 453, 469, 469, 341, 213, 341, 87, 127]) (by decide +kernel))

theorem certified9_100 : Tree.Certified (pack9_100.zip asks9_100) :=
  Tree.chunk part0 (Tree.chunk part1 (Tree.chunk part2 (Tree.chunk part3 (Tree.chunk part4 (Tree.chunk part5 (Tree.chunk part6 (Tree.chunk part7 (Tree.chunk part8 (Tree.chunk part9 (Tree.chunk part10 (Tree.chunk part11 (Tree.chunk part12 (Tree.chunk part13 (Tree.chunk part14 (Tree.chunk part15 (Tree.chunk part16 (Tree.chunk part17 (Tree.chunk part18 (Tree.chunk part19 (Tree.chunk part20 (Tree.chunk part21 (Tree.chunk part22 (Tree.chunk part23 (Tree.chunk part24 (Tree.chunk part25 (Tree.chunk part26 (Tree.chunk part27 (Tree.chunk part28 (Tree.chunk part29 (Tree.chunk part30 (Tree.chunk part31 (Tree.stop))))))))))))))))))))))))))))))))
end DFlat.Cartwheel

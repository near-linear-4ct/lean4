import At0_25_0
import At0_25_1
import At0_25_2
import At0_25_3
import At0_25_4

namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
theorem test0_25 : Stage tree0 (expand statesGroup25) out25 := concat (expand statesGroup25) out25 (a:=0) (b:=0) 48 0 block0_25_0 (concat (expand statesGroup25) out25 (a:=48) (b:=0) 48 0 block0_25_48 (concat (expand statesGroup25) out25 (a:=96) (b:=0) 48 0 block0_25_96 (concat (expand statesGroup25) out25 (a:=144) (b:=0) 48 0 block0_25_144 (concat (expand statesGroup25) out25 (a:=192) (b:=0) 48 0 block0_25_192 (concat (expand statesGroup25) out25 (a:=240) (b:=0) 48 2 block0_25_240 (concat (expand statesGroup25) out25 (a:=288) (b:=2) 48 4 block0_25_288 (concat (expand statesGroup25) out25 (a:=336) (b:=6) 48 7 block0_25_336 (block0_25_384))))))))
end DFlat.Flat

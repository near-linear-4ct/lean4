import At0_9_0
import At0_9_1
import At0_9_2
import At0_9_3
import At0_9_4

namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
theorem test0_9 : Stage tree0 (expand statesGroup9) out9 := concat (expand statesGroup9) out9 (a:=0) (b:=0) 48 0 block0_9_0 (concat (expand statesGroup9) out9 (a:=48) (b:=0) 48 3 block0_9_48 (concat (expand statesGroup9) out9 (a:=96) (b:=3) 48 0 block0_9_96 (concat (expand statesGroup9) out9 (a:=144) (b:=3) 48 0 block0_9_144 (concat (expand statesGroup9) out9 (a:=192) (b:=3) 48 8 block0_9_192 (concat (expand statesGroup9) out9 (a:=240) (b:=11) 48 11 block0_9_240 (concat (expand statesGroup9) out9 (a:=288) (b:=22) 48 7 block0_9_288 (concat (expand statesGroup9) out9 (a:=336) (b:=29) 48 10 block0_9_336 (block0_9_384))))))))
end DFlat.Flat

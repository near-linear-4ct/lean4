import At0_30_0
import At0_30_1
import At0_30_2

namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
theorem test0_30 : Stage tree0 (expand statesGroup30) out30 := concat (expand statesGroup30) out30 (a:=0) (b:=0) 48 1 block0_30_0 (concat (expand statesGroup30) out30 (a:=48) (b:=1) 48 1 block0_30_48 (concat (expand statesGroup30) out30 (a:=96) (b:=2) 48 4 block0_30_96 (concat (expand statesGroup30) out30 (a:=144) (b:=6) 48 3 block0_30_144 (concat (expand statesGroup30) out30 (a:=192) (b:=9) 48 0 block0_30_192 (block0_30_240)))))
end DFlat.Flat

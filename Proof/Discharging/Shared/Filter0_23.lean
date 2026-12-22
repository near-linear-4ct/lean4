import At0_23_0
import At0_23_1
import At0_23_2

namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
theorem test0_23 : Stage tree0 (expand statesGroup23) out23 := concat (expand statesGroup23) out23 (a:=0) (b:=0) 48 0 block0_23_0 (concat (expand statesGroup23) out23 (a:=48) (b:=0) 48 0 block0_23_48 (concat (expand statesGroup23) out23 (a:=96) (b:=0) 48 0 block0_23_96 (concat (expand statesGroup23) out23 (a:=144) (b:=0) 48 0 block0_23_144 (concat (expand statesGroup23) out23 (a:=192) (b:=0) 48 2 block0_23_192 (block0_23_240)))))
end DFlat.Flat

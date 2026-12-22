import At0_24_0
import At0_24_1
import At0_24_2
import At0_24_3
import At0_24_4

namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
theorem test0_24 : Stage tree0 (expand statesGroup24) out24 := concat (expand statesGroup24) out24 (a:=0) (b:=0) 48 9 block0_24_0 (concat (expand statesGroup24) out24 (a:=48) (b:=9) 48 10 block0_24_48 (concat (expand statesGroup24) out24 (a:=96) (b:=19) 48 0 block0_24_96 (concat (expand statesGroup24) out24 (a:=144) (b:=19) 48 0 block0_24_144 (concat (expand statesGroup24) out24 (a:=192) (b:=19) 48 0 block0_24_192 (concat (expand statesGroup24) out24 (a:=240) (b:=19) 48 0 block0_24_240 (concat (expand statesGroup24) out24 (a:=288) (b:=19) 48 0 block0_24_288 (concat (expand statesGroup24) out24 (a:=336) (b:=19) 48 0 block0_24_336 (concat (expand statesGroup24) out24 (a:=384) (b:=19) 48 0 block0_24_384 (block0_24_432)))))))))
end DFlat.Flat

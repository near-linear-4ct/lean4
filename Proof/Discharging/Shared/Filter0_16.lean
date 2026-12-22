import At0_16_0
import At0_16_1
import At0_16_2
import At0_16_3
import At0_16_4
import At0_16_5
import At0_16_6

namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
theorem test0_16 : Stage tree0 (expand statesGroup16) out16 := concat (expand statesGroup16) out16 (a:=0) (b:=0) 48 1 block0_16_0 (concat (expand statesGroup16) out16 (a:=48) (b:=1) 48 0 block0_16_48 (concat (expand statesGroup16) out16 (a:=96) (b:=1) 48 0 block0_16_96 (concat (expand statesGroup16) out16 (a:=144) (b:=1) 48 0 block0_16_144 (concat (expand statesGroup16) out16 (a:=192) (b:=1) 48 1 block0_16_192 (concat (expand statesGroup16) out16 (a:=240) (b:=2) 48 2 block0_16_240 (concat (expand statesGroup16) out16 (a:=288) (b:=4) 48 1 block0_16_288 (concat (expand statesGroup16) out16 (a:=336) (b:=5) 48 2 block0_16_336 (concat (expand statesGroup16) out16 (a:=384) (b:=7) 48 0 block0_16_384 (concat (expand statesGroup16) out16 (a:=432) (b:=7) 48 0 block0_16_432 (concat (expand statesGroup16) out16 (a:=480) (b:=7) 48 4 block0_16_480 (concat (expand statesGroup16) out16 (a:=528) (b:=11) 48 0 block0_16_528 (concat (expand statesGroup16) out16 (a:=576) (b:=11) 48 0 block0_16_576 (block0_16_624)))))))))))))
end DFlat.Flat

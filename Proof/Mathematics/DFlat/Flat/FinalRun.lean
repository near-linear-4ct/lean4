import CachedRun0
import CachedRun32
import CachedRun64
import CachedRun96
import CachedRun128
import CachedRun160
import CachedRun192
import CachedRun224
import CachedRun256
import CachedRun288
import CachedRun320
import CachedRun352
import CachedRun384
import CachedRun416

namespace DFlat.Flat
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem step3 : removed pool3 (pool3.zip eliminate3) :=
  (@head_test pool3 ((pool3.zip eliminate3).drop 0) 32 kills0 (@head_test pool3 ((pool3.zip eliminate3).drop 32) 32 kills32 (@head_test pool3 ((pool3.zip eliminate3).drop 64) 32 kills64 (@head_test pool3 ((pool3.zip eliminate3).drop 96) 32 kills96 (@head_test pool3 ((pool3.zip eliminate3).drop 128) 32 kills128 (@head_test pool3 ((pool3.zip eliminate3).drop 160) 32 kills160 (@head_test pool3 ((pool3.zip eliminate3).drop 192) 32 kills192 (@head_test pool3 ((pool3.zip eliminate3).drop 224) 32 kills224 (@head_test pool3 ((pool3.zip eliminate3).drop 256) 32 kills256 (@head_test pool3 ((pool3.zip eliminate3).drop 288) 32 kills288 (@head_test pool3 ((pool3.zip eliminate3).drop 320) 32 kills320 (@head_test pool3 ((pool3.zip eliminate3).drop 352) 32 kills352 (@head_test pool3 ((pool3.zip eliminate3).drop 384) 32 kills384 (@head_test pool3 ((pool3.zip eliminate3).drop 416) 32 kills416 (none_left pool3)))))))))))))))

theorem step4 : (pool4.zip eliminate4).all (checkOne pool4) = true := by decide +kernel

theorem len3 : pool3.length = eliminate3.length := by decide +kernel
theorem len4 : pool4.length = eliminate4.length := by decide +kernel

theorem empty5 : keep pool4 eliminate4 = [] := by
  have h : (keep pool4 eliminate4).isEmpty = true := by decide +kernel
  exact List.isEmpty_iff.mp h

end DFlat.Flat

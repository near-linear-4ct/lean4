import ReverseStar
import AdjProbeRows128
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders8192_1634 : Rules.Star.Rows := [[0, 1, 2, 24, 21, 25, 19, 18, 16, 17], [12, 13, 17, 15, 18, 23, 26], [0, 15, 16, 13, 14], [15, 19, 20, 23, 16], [15, 25, 22, 20, 18], [9, 23, 18, 19, 22], [4, 5, 25, 15, 24], [7, 8, 9, 20, 19, 25], [9, 10, 26, 16, 18, 20], [2, 3, 4, 21, 15], [5, 6, 7, 22, 19, 15, 21], [10, 11, 12, 16, 23]]
theorem checkedRing8192_1634 : ReverseStar.ringCheck adjRow8192 orders8192_1634 = true := by decide +kernel
end DFlat.Cartwheel.Cover

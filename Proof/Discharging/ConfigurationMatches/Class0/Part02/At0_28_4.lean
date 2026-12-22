import Exposure28
import RimLabels19
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_28_384 : Stage tree0 (((expand statesGroup28).drop 384).take 48) ((out28.drop 45).take 3) := checkedIndexed [labelChart55675586, labelChart55675658, labelChart55675757, labelChart55676577, labelChart55676578, labelChart55677567, labelChart55677568, labelChart55677656] 0x450444444444444444444444444444444444464404404444 (by decide +kernel)
theorem block0_28_432 : Stage tree0 ((expand statesGroup28).drop 432) (out28.drop 48) := checkedIndexed [labelChart55677656, labelChart55685568] 0x44444444444444444444 (by decide +kernel)
end DFlat.Flat

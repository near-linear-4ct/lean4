import Exposure30
import RimLabels21
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_30_192 : Stage tree0 (((expand statesGroup30).drop 192).take 48) ((out30.drop 9).take 0) := checkedIndexed [labelChart55865657, labelChart55865658, labelChart55865776, labelChart55865777, labelChart55875657, labelChart55875658, labelChart55875676] 0x333333333333333333333333333333333333883333333333 (by decide +kernel)
theorem block0_30_240 : Stage tree0 ((expand statesGroup30).drop 240) (out30.drop 9) := checkedIndexed [labelChart56565777, labelChart56575777, labelChart56577568, labelChart56577577, labelChart56577658] 0x444444446666866777666 (by decide +kernel)
end DFlat.Flat

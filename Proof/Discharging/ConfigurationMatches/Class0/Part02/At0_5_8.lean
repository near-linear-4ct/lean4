import Exposure5
import RimLabels24
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_5_768 : Stage tree0 (((expand statesGroup5).drop 768).take 48) ((out5.drop 39).take 0) := checkedIndexed [labelChart5576786] 0x355533333333333333355555555555533333355555533333 (by decide +kernel)
theorem block0_5_816 : Stage tree0 (((expand statesGroup5).drop 816).take 48) ((out5.drop 39).take 0) := checkedIndexed [labelChart5576786, labelChart5576787] 0x553335333335555335533335333333333355555533333333 (by decide +kernel)
end DFlat.Flat

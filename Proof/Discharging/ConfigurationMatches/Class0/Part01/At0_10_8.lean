import Exposure10
import RimLabels1
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_10_768 : Stage tree0 (((expand statesGroup10).drop 768).take 48) ((out10.drop 134).take 7) := checkedIndexed [labelChart5657676, labelChart5657677] 0x444444464447444444444400447447404447440440444400 (by decide +kernel)
theorem block0_10_816 : Stage tree0 ((expand statesGroup10).drop 816) (out10.drop 141) := checkedIndexed [labelChart5657678] 0x64644 (by decide +kernel)
end DFlat.Flat

import Exposure3
import RimLabels22
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_3_768 : Stage tree0 (((expand statesGroup3).drop 768).take 48) ((out3.drop 36).take 3) := checkedIndexed [labelChart5568757, labelChart5568758, labelChart5568766, labelChart5568767] 0x544444544444444444044544544444444444444444044044 (by decide +kernel)
theorem block0_3_816 : Stage tree0 (((expand statesGroup3).drop 816).take 48) ((out3.drop 39).take 0) := checkedIndexed [labelChart5568767] 0x444544444444444544444444444444544544544444544444 (by decide +kernel)
end DFlat.Flat

import Exposure16
import RimLabels7
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_16_576 : Stage tree0 (((expand statesGroup16).drop 576).take 48) ((out16.drop 11).take 0) := checkedIndexed [labelChart5686587, labelChart5686588, labelChart5686676] 0x333333333333333333333333333333333333333333333333 (by decide +kernel)
theorem block0_16_624 : Stage tree0 ((expand statesGroup16).drop 624) (out16.drop 11) := checkedIndexed [labelChart5686676, labelChart5686677] 0x33333333333333333333333333333333333333333333333 (by decide +kernel)
end DFlat.Flat

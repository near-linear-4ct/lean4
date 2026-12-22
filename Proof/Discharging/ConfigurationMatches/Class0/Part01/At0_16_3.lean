import Exposure16
import RimLabels7
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_16_288 : Stage tree0 (((expand statesGroup16).drop 288).take 48) ((out16.drop 4).take 1) := checkedIndexed [labelChart5685758, labelChart5685768, labelChart5685776] 0x333333333333333333333333703333333333333337333333 (by decide +kernel)
theorem block0_16_336 : Stage tree0 (((expand statesGroup16).drop 336).take 48) ((out16.drop 5).take 2) := checkedIndexed [labelChart5685776] 0x335333333333336633333333533363330333033333333333 (by decide +kernel)
end DFlat.Flat

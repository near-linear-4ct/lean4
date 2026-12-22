import Exposure16
import RimLabels7
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_16_480 : Stage tree0 (((expand statesGroup16).drop 480).take 48) ((out16.drop 7).take 4) := checkedIndexed [labelChart5685786, labelChart5685787, labelChart5685857] 0x300333333070733333333333333333333333333333333333 (by decide +kernel)
theorem block0_16_528 : Stage tree0 (((expand statesGroup16).drop 528).take 48) ((out16.drop 11).take 0) := checkedIndexed [labelChart5685857, labelChart5685876, labelChart5685886, labelChart5686578, labelChart5686587] 0x333333333333333333333333333333333333333333333333 (by decide +kernel)
end DFlat.Flat

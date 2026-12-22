import Exposure16
import RimLabels7
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_16_192 : Stage tree0 (((expand statesGroup16).drop 192).take 48) ((out16.drop 1).take 1) := checkedIndexed [labelChart5685687, labelChart5685688, labelChart5685757] 0x333333333333333333333073333333333336666766676663 (by decide +kernel)
theorem block0_16_240 : Stage tree0 (((expand statesGroup16).drop 240).take 48) ((out16.drop 2).take 2) := checkedIndexed [labelChart5685757, labelChart5685758] 0x333373533333333333333333330303733333333333333333 (by decide +kernel)
end DFlat.Flat

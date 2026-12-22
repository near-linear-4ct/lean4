import Exposure16
import RimLabels7
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_16_0 : Stage tree0 (((expand statesGroup16).drop 0).take 48) ((out16.drop 0).take 1) := checkedIndexed [labelChart5678657, labelChart5678658, labelChart5678666, labelChart5678668, labelChart5678676] 0x333333333333333333333333333333333333333344443033 (by decide +kernel)
theorem block0_16_48 : Stage tree0 (((expand statesGroup16).drop 48).take 48) ((out16.drop 1).take 0) := checkedIndexed [labelChart5678676, labelChart5678677] 0x333443333444433333333333333333333333333333333333 (by decide +kernel)
end DFlat.Flat

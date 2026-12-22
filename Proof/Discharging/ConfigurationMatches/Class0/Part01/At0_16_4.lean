import Exposure16
import RimLabels7
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_16_384 : Stage tree0 (((expand statesGroup16).drop 384).take 48) ((out16.drop 7).take 0) := checkedIndexed [labelChart5685776, labelChart5685777] 0x333333333333333333333333333333333333333333333333 (by decide +kernel)
theorem block0_16_432 : Stage tree0 (((expand statesGroup16).drop 432).take 48) ((out16.drop 7).take 0) := checkedIndexed [labelChart5685777, labelChart5685778, labelChart5685786] 0x333333333333333333333333333333333333333333333333 (by decide +kernel)
end DFlat.Flat

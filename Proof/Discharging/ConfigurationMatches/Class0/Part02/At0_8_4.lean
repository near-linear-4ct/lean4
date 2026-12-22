import Exposure8
import RimLabels27
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_8_384 : Stage tree0 (((expand statesGroup8).drop 384).take 48) ((out8.drop 0).take 0) := checkedIndexed [labelChart5586757, labelChart5586758, labelChart5586767, labelChart5586776] 0x333333333333333333333333333333333333333333333333 (by decide +kernel)
theorem block0_8_432 : Stage tree0 (((expand statesGroup8).drop 432).take 48) ((out8.drop 0).take 0) := checkedIndexed [labelChart5586776, labelChart5586777, labelChart5586786, labelChart5586787] 0x333333333333333333333333333333333333333333333333 (by decide +kernel)
end DFlat.Flat

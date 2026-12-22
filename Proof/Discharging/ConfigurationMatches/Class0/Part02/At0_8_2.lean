import Exposure8
import RimLabels27
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_8_192 : Stage tree0 (((expand statesGroup8).drop 192).take 48) ((out8.drop 0).take 0) := checkedIndexed [labelChart5586666, labelChart5586667, labelChart5586677] 0x333333333333333333333333333333333333333333333333 (by decide +kernel)
theorem block0_8_240 : Stage tree0 (((expand statesGroup8).drop 240).take 48) ((out8.drop 0).take 0) := checkedIndexed [labelChart5586677, labelChart5586678, labelChart5586687, labelChart5586757] 0x333333333333333333333333333333333333333333333333 (by decide +kernel)
end DFlat.Flat

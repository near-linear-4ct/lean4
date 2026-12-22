import Exposure4
import RimLabels23
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_4_1920 : Stage tree0 (((expand statesGroup4).drop 1920).take 48) ((out4.drop 246).take 0) := checkedIndexed [labelChart5576576, labelChart5576577] 0x333333333333333333333333333333333333333333333333 (by decide +kernel)
theorem block0_4_1968 : Stage tree0 ((expand statesGroup4).drop 1968) (out4.drop 246) := checkedIndexed [labelChart5576577, labelChart5576578, labelChart5576586] 0x3333333333333333333333333333333333333333333 (by decide +kernel)
end DFlat.Flat

import Exposure23
import RimLabels15
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_23_192 : Stage tree0 (((expand statesGroup23).drop 192).take 48) ((out23.drop 0).take 2) := checkedIndexed [labelChart5866678, labelChart5866687, labelChart5866766, labelChart5866767] 0x222222205225055222222222222222222222222222222222 (by decide +kernel)
theorem block0_23_240 : Stage tree0 ((expand statesGroup23).drop 240) (out23.drop 2) := checkedIndexed [labelChart5866767, labelChart5866776, labelChart5866777, labelChart5866787, labelChart5866876, labelChart5867587, labelChart5867588, labelChart5867666] 0x242442242222222222222222226622222222222222222 (by decide +kernel)
end DFlat.Flat

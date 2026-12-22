import Exposure24
import RimLabels16
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_24_0 : Stage tree0 (((expand statesGroup24).drop 0).take 48) ((out24.drop 0).take 9) := checkedIndexed [labelChart5867667, labelChart5867676, labelChart5867677, labelChart5867766] 0x200242442420044054440002222662222222226602222442 (by decide +kernel)
theorem block0_24_48 : Stage tree0 (((expand statesGroup24).drop 48).take 48) ((out24.drop 9).take 10) := checkedIndexed [labelChart5867766, labelChart5867776, labelChart5867866] 0x242242222444260044444455442444504450202000044025 (by decide +kernel)
end DFlat.Flat

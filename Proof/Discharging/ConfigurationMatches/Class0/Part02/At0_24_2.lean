import Exposure24
import RimLabels16
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_24_192 : Stage tree0 (((expand statesGroup24).drop 192).take 48) ((out24.drop 19).take 0) := checkedIndexed [labelChart5886686, labelChart5886766, labelChart6666767, labelChart6666768, labelChart6666777, labelChart6666787, labelChart6666867, labelChart6667667, labelChart6667668, labelChart6667677] 0x444444444444444445555555577755555557522222222222 (by decide +kernel)
theorem block0_24_240 : Stage tree0 (((expand statesGroup24).drop 240).take 48) ((out24.drop 19).take 0) := checkedIndexed [labelChart6667677] 0x664444444444444444777744447444444446744444444444 (by decide +kernel)
end DFlat.Flat

import Exposure0
import RimLabels0
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_0_192 : Stage tree0 (((expand statesGroup0).drop 192).take 48) ((out0.drop 10).take 0) := checkedIndexed [labelChart5556757] 0x555555555555555555555555555555555555555555555555 (by decide +kernel)
theorem block0_0_240 : Stage tree0 (((expand statesGroup0).drop 240).take 48) ((out0.drop 10).take 4) := checkedIndexed [labelChart5556758, labelChart5556766] 0x55555550555505550555555555555555555555555555555 (by decide +kernel)
end DFlat.Flat

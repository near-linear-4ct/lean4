import Exposure4
import RimLabels23
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_4_192 : Stage tree0 (((expand statesGroup4).drop 192).take 48) ((out4.drop 49).take 32) := checkedIndexed [labelChart5575757] 0x50000055500055000005050505050505050505000000 (by decide +kernel)
theorem block0_4_240 : Stage tree0 (((expand statesGroup4).drop 240).take 48) ((out4.drop 81).take 35) := checkedIndexed [labelChart5575757] 0x5050505050500000000000000000005050505500055 (by decide +kernel)
end DFlat.Flat

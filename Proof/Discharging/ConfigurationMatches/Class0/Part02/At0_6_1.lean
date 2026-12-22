import Exposure6
import RimLabels25
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_6_96 : Stage tree0 (((expand statesGroup6).drop 96).take 48) ((out6.drop 17).take 27) := checkedIndexed [labelChart5577656] 0x444000044440000040003030303000040400040444444000 (by decide +kernel)
theorem block0_6_144 : Stage tree0 (((expand statesGroup6).drop 144).take 48) ((out6.drop 44).take 6) := checkedIndexed [labelChart5577656, labelChart5577657, labelChart5577658, labelChart5577666] 0x444444444343434344444444433333477773334440000004 (by decide +kernel)
end DFlat.Flat

import Exposure15
import RimLabels6
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_15_480 : Stage tree0 (((expand statesGroup15).drop 480).take 48) ((out15.drop 55).take 0) := checkedIndexed [labelChart5677577] 0x434433344433333343434344433344334433333333434433 (by decide +kernel)
theorem block0_15_528 : Stage tree0 (((expand statesGroup15).drop 528).take 48) ((out15.drop 55).take 0) := checkedIndexed [labelChart5677577, labelChart5677578] 0x333344333334344363747343733336644334333663474343 (by decide +kernel)
end DFlat.Flat

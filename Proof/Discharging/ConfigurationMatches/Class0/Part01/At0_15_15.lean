import Exposure15
import RimLabels6
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_15_1440 : Stage tree0 (((expand statesGroup15).drop 1440).take 48) ((out15.drop 167).take 4) := checkedIndexed [labelChart5677776, labelChart5677876, labelChart5678568] 0x343434343556343333360453333333333003356333304463 (by decide +kernel)
theorem block0_15_1488 : Stage tree0 ((expand statesGroup15).drop 1488) (out15.drop 171) := checkedIndexed [labelChart5678568, labelChart5678576, labelChart5678577, labelChart5678578, labelChart5678586, labelChart5678588] 0x33333333333333333333333333333333333333333333333 (by decide +kernel)
end DFlat.Flat

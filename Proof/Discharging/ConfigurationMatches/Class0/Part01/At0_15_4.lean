import Exposure15
import RimLabels6
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_15_384 : Stage tree0 (((expand statesGroup15).drop 384).take 48) ((out15.drop 44).take 8) := checkedIndexed [labelChart5677576] 0x444444444333333333333333333333333333300600000660 (by decide +kernel)
theorem block0_15_432 : Stage tree0 (((expand statesGroup15).drop 432).take 48) ((out15.drop 52).take 3) := checkedIndexed [labelChart5677576, labelChart5677577] 0x344444444434366434333334444333344440060444444444 (by decide +kernel)
end DFlat.Flat

import Exposure3
import RimLabels22
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_3_384 : Stage tree0 (((expand statesGroup3).drop 384).take 48) ((out3.drop 33).take 0) := checkedIndexed [labelChart5567867, labelChart5567876, labelChart5568557, labelChart5568558, labelChart5568567] 0x444444444444444444444444444444444445454554444444 (by decide +kernel)
theorem block0_3_432 : Stage tree0 (((expand statesGroup3).drop 432).take 48) ((out3.drop 33).take 0) := checkedIndexed [labelChart5568567, labelChart5568568, labelChart5568576] 0x444444444444444444444444444444444444444444444444 (by decide +kernel)
end DFlat.Flat

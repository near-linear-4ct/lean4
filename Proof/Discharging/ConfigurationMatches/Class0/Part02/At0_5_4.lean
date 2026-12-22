import Exposure5
import RimLabels24
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_5_384 : Stage tree0 (((expand statesGroup5).drop 384).take 48) ((out5.drop 17).take 1) := checkedIndexed [labelChart5576757] 0x555333555303535555333333555533533333333333333333 (by decide +kernel)
theorem block0_5_432 : Stage tree0 (((expand statesGroup5).drop 432).take 48) ((out5.drop 18).take 0) := checkedIndexed [labelChart5576757, labelChart5576758, labelChart5576766, labelChart5576767] 0x333333333333333333333333333333333553333333777333 (by decide +kernel)
end DFlat.Flat

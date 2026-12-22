import Exposure12
import RimLabels3
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_12_192 : Stage tree0 (((expand statesGroup12).drop 192).take 48) ((out12.drop 22).take 6) := checkedIndexed [labelChart5665786, labelChart5665787, labelChart5665876, labelChart5666677, labelChart5666678, labelChart5666757, labelChart5666758, labelChart5666766] 0x55555575055555555660000555566666666656566666666 (by decide +kernel)
theorem block0_12_240 : Stage tree0 (((expand statesGroup12).drop 240).take 48) ((out12.drop 28).take 10) := checkedIndexed [labelChart5666766, labelChart5666767] 0x555555555555555755055555555555555557055700000000 (by decide +kernel)
end DFlat.Flat

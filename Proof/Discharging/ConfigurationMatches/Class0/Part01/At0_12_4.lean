import Exposure12
import RimLabels3
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_12_384 : Stage tree0 (((expand statesGroup12).drop 384).take 48) ((out12.drop 63).take 16) := checkedIndexed [labelChart5666776, labelChart5666777] 0x660055557750067000705070007005566556655665566005 (by decide +kernel)
theorem block0_12_432 : Stage tree0 (((expand statesGroup12).drop 432).take 48) ((out12.drop 79).take 14) := checkedIndexed [labelChart5666777] 0x55755757557600606055556060606076065606055556600 (by decide +kernel)
end DFlat.Flat

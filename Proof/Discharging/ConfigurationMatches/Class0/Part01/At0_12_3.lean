import Exposure12
import RimLabels3
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_12_288 : Stage tree0 (((expand statesGroup12).drop 288).take 48) ((out12.drop 38).take 12) := checkedIndexed [labelChart5666767, labelChart5666768, labelChart5666776] 0x656005055555555556655560606656066065600050055555 (by decide +kernel)
theorem block0_12_336 : Stage tree0 (((expand statesGroup12).drop 336).take 48) ((out12.drop 50).take 13) := checkedIndexed [labelChart5666776] 0x505555555555556655560606656066065600050056565 (by decide +kernel)
end DFlat.Flat

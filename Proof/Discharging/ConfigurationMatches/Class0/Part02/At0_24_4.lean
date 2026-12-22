import Exposure24
import RimLabels16
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_24_384 : Stage tree0 (((expand statesGroup24).drop 384).take 48) ((out24.drop 19).take 0) := checkedIndexed [labelChart6667687, labelChart6667767] 0x444444444444444444444444444445544554457445744444 (by decide +kernel)
theorem block0_24_432 : Stage tree0 ((expand statesGroup24).drop 432) (out24.drop 19) := checkedIndexed [labelChart6667767] 0x444444544444444447444444474444444 (by decide +kernel)
end DFlat.Flat

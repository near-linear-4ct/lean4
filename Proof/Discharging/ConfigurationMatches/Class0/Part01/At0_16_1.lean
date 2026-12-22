import Exposure16
import RimLabels7
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_16_96 : Stage tree0 (((expand statesGroup16).drop 96).take 48) ((out16.drop 1).take 0) := checkedIndexed [labelChart5678677, labelChart5678678, labelChart5678757, labelChart5678758, labelChart5678766] 0x453333333333333434343333433343343344333333433443 (by decide +kernel)
theorem block0_16_144 : Stage tree0 (((expand statesGroup16).drop 144).take 48) ((out16.drop 1).take 0) := checkedIndexed [labelChart5678766, labelChart5678767, labelChart5678768, labelChart5678776, labelChart5678876, labelChart5685687] 0x333333333333333333334333434343433533433533333345 (by decide +kernel)
end DFlat.Flat

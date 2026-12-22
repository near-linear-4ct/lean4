import Exposure24
import RimLabels16
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_24_96 : Stage tree0 (((expand statesGroup24).drop 96).take 48) ((out24.drop 19).take 0) := checkedIndexed [labelChart5867866, labelChart5867876, labelChart5875876, labelChart5876588, labelChart5876666, labelChart5876668, labelChart5876676, labelChart5876686] 0x333333333333332233333333333332333323224242244242 (by decide +kernel)
theorem block0_24_144 : Stage tree0 (((expand statesGroup24).drop 144).take 48) ((out24.drop 19).take 0) := checkedIndexed [labelChart5876687, labelChart5876766, labelChart5876776, labelChart5876786, labelChart5876787, labelChart5876876, labelChart5886686] 0x222223323333333333333333332323333232232232222222 (by decide +kernel)
end DFlat.Flat

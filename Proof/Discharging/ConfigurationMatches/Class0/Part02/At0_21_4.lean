import Exposure21
import RimLabels13
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_21_384 : Stage tree0 (((expand statesGroup21).drop 384).take 48) ((out21.drop 2).take 4) := checkedIndexed [labelChart5776658, labelChart5776666, labelChart5776667, labelChart5776668] 0x333322222222233322222222200002333333332222222222 (by decide +kernel)
theorem block0_21_432 : Stage tree0 (((expand statesGroup21).drop 432).take 48) ((out21.drop 6).take 0) := checkedIndexed [labelChart5776668, labelChart5776676] 0x222222222233222222222222277222222222337233722223 (by decide +kernel)
end DFlat.Flat

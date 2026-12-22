import Exposure20
import RimLabels12
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_20_384 : Stage tree0 (((expand statesGroup20).drop 384).take 48) ((out20.drop 3).take 0) := checkedIndexed [labelChart5767677, labelChart5767758] 0x222222222222222222222222222222244222422222222246 (by decide +kernel)
theorem block0_20_432 : Stage tree0 (((expand statesGroup20).drop 432).take 48) ((out20.drop 3).take 0) := checkedIndexed [labelChart5767758] 0x222455422222222222222244224422422242224242222222 (by decide +kernel)
end DFlat.Flat

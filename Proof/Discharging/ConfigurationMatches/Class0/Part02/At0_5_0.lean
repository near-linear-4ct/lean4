import Exposure5
import RimLabels24
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_5_0 : Stage tree0 (((expand statesGroup5).drop 0).take 48) ((out5.drop 0).take 3) := checkedIndexed [labelChart5576587, labelChart5576588, labelChart5576656] 0x330003333333333333333333333333333333333333333333 (by decide +kernel)
theorem block0_5_48 : Stage tree0 (((expand statesGroup5).drop 48).take 48) ((out5.drop 3).take 13) := checkedIndexed [labelChart5576656, labelChart5576666, labelChart5576667] 0x333333033303003300333333003303033333330003333333 (by decide +kernel)
end DFlat.Flat

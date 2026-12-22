import Exposure5
import RimLabels24
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_5_576 : Stage tree0 (((expand statesGroup5).drop 576).take 48) ((out5.drop 18).take 0) := checkedIndexed [labelChart5576767, labelChart5576768] 0x333333333333333333333333333333333333333333333333 (by decide +kernel)
theorem block0_5_624 : Stage tree0 (((expand statesGroup5).drop 624).take 48) ((out5.drop 18).take 9) := checkedIndexed [labelChart5576776] 0x333333333333300355330533300300330033366366336633 (by decide +kernel)
end DFlat.Flat

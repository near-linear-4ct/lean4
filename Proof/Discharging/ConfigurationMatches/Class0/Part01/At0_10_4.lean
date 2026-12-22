import Exposure10
import RimLabels1
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_10_384 : Stage tree0 (((expand statesGroup10).drop 384).take 48) ((out10.drop 90).take 16) := checkedIndexed [labelChart5656777, labelChart5656778] 0x770066065777676005077000005557700006770555555555 (by decide +kernel)
theorem block0_10_432 : Stage tree0 (((expand statesGroup10).drop 432).take 48) ((out10.drop 106).take 7) := checkedIndexed [labelChart5656778, labelChart5656786, labelChart5656787, labelChart5656788, labelChart5656857] 0x555555555555555555656655555555555500005555600066 (by decide +kernel)
end DFlat.Flat

import Exposure1
import RimLabels11
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_1_384 : Stage tree0 (((expand statesGroup1).drop 384).take 48) ((out1.drop 33).take 24) := checkedIndexed [labelChart5565677] 0x6066666600000000000000600666006666666660066660 (by decide +kernel)
theorem block0_1_432 : Stage tree0 (((expand statesGroup1).drop 432).take 48) ((out1.drop 57).take 30) := checkedIndexed [labelChart5565677, labelChart5565678] 0x666000000000666600006666000006000606070700006060 (by decide +kernel)
end DFlat.Flat

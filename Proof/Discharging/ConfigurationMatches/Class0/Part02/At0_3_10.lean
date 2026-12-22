import Exposure3
import RimLabels22
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_3_960 : Stage tree0 (((expand statesGroup3).drop 960).take 48) ((out3.drop 57).take 24) := checkedIndexed [labelChart5575577] 0x300030000000000000000006666760076663333766633330 (by decide +kernel)
theorem block0_3_1008 : Stage tree0 ((expand statesGroup3).drop 1008) (out3.drop 81) := checkedIndexed [labelChart5575577] 0x300007703000 (by decide +kernel)
end DFlat.Flat
